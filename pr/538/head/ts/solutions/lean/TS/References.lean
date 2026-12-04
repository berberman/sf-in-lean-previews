import TS.Stlc
import TS.Smallstep
import LF.CustomTactics

import SFLCompat

--  # References: Typing Mutable References

--  Up to this point, we have considered a variety of *pure* language
--  features, including functional abstraction, basic types such as numbers
--  and booleans, and structured types such as records and variants. These
--  features form the backbone of most programming languages — including
--  purely functional languages such as Haskell and "mostly functional"
--  languages such as ML, as well as imperative languages such as C and
--  object-oriented languages such as Java, C#, and Scala.
--
--  Most practical languages also include various *impure* features that
--  cannot be described in the simple semantic framework we have used so
--  far. In particular, besides just yielding results, computation in these
--  languages may assign to mutable variables (reference cells, arrays,
--  mutable record fields, etc.); perform input and output to files,
--  displays, or network connections; make non-local transfers of control
--  via exceptions, jumps, or continuations; engage in inter-process
--  synchronization and communication; and so on. In the literature on
--  programming languages, such "side effects" of computation are
--  collectively referred to as *computational effects*.
--
--  In this chapter, we'll see how one sort of computational effect —
--  mutable references — can be added to the calculi we have studied. The
--  main extension will be dealing explicitly with a *store* (or *heap*)
--  and *pointers* that name store locations. This extension is fairly
--  straightforward to define; the most interesting part is the refinement
--  we need to make to the statement of the type preservation theorem.

--  ## Definitions

--  Pretty much every programming language provides some form of assignment
--  operation that changes the contents of a previously allocated piece of
--  storage. (Lean is a rare exception!)
--
--  In some languages — notably ML and its relatives — the mechanisms for
--  name binding and those for assignment are kept separate. We can have a
--  variable `x` whose *value* is the number `5`, or we can have a variable
--  `y` whose value is a *reference* (or *pointer*) to a mutable cell whose
--  current contents is `5`. These are different things, and the difference
--  is visible to the programmer. We can add `x` to another number, but not
--  assign to it. We can use `y` to assign a new value to the cell that it
--  points to (by writing `y:=84`), but we cannot use `y` directly as an
--  argument to an operation like `+`. Instead, we must explicitly
--  *dereference* it, writing `!y` to obtain its current contents.
--
--  In most other languages — in particular, in all members of the C
--  family, including Java — *every* variable name refers to a mutable
--  cell, and the operation of dereferencing a variable to obtain its
--  current contents is implicit.
--
--  For purposes of formal study, it is useful to keep these mechanisms
--  separate. The development in this chapter will closely follow ML's
--  model. Applying the lessons learned here to C-like languages is a
--  straightforward matter of collapsing some distinctions and rendering
--  some operations such as dereferencing implicit instead of explicit.

--  ### Syntax

--  In this chapter, we study adding mutable references to the simply-typed
--  lambda calculus with natural numbers.

namespace STLCRef

open scoped MyGetElem

--  The basic operations on references are *allocation*, *dereferencing*,
--  and *assignment*.
--  - To allocate a reference, we use the `ref` operator, providing an
--    initial value for the new cell.
--
--    For example, `ref 5` creates a new cell containing the value `5` and
--    reduces to a reference to that cell.
--
--  - To read the current value of this cell, we use the dereferencing
--    operator `!`.
--
--    For example, `!(ref 5)` reduces to `5`.
--
--  - To change the value stored in a cell, we use the assignment operator.
--
--    If `r` is a reference, `r := 7` will store the value `7` in the cell
--    referenced by `r`.

--  ### Types

--  We start with the simply typed lambda calculus over the natural
--  numbers. Besides the base natural-number type and arrow types, we add
--  two more types to deal with references. First, we need the *unit type*,
--  which we will use as the result type of an assignment operation. We
--  then add *reference types*.
--
--  If `τ` is a type, then `Ref τ` is the type of references to cells
--  holding values of type `τ`.

--  τ ::= Nat
--      | Unit
--      | τ → τ
--      | Ref τ

inductive Ty : Type :=
  | nat : Ty
  | unit : Ty
  | arrow : Ty → Ty → Ty
  | ref : Ty → Ty

--  ### Terms

--  Besides the usual variables, abstractions, applications, terms related
--  to natural numbers, and `unit`, we need four more sorts of terms to
--  handle mutable references:

--  t ::= ref t     (reference)
--      | ! t       (dereference)
--      | t := t    (assignment)
--      | l         (location)

inductive Tm  : Type :=
  -- STLC with numbers:
  | var    : String → Tm
  | app    : Tm → Tm → Tm
  | abs    : String → Ty → Tm → Tm
  | const  : Nat → Tm
  | succ    : Tm → Tm
  | pred    : Tm → Tm
  | mult    : Tm → Tm → Tm
  | ite0  : Tm → Tm → Tm → Tm
  -- New terms:
  | unit   : Tm
  | ref    : Tm → Tm
  | deref  : Tm → Tm
  | assign : Tm → Tm → Tm
  | loc    : Nat → Tm

--  THE FOLLOWING DETAILS CAN BE SKIPPED (Notation)
scoped syntax:max num : stlcTm
scoped syntax:60 stlcTm:60 " * " stlcTm:61 : stlcTm
scoped syntax:50 "if0 " stlcTm:51 " then " stlcTm:50 " else " stlcTm:50 : stlcTm

scoped syntax:60 stlcTm:60 " := " stlcTm:61 : stlcTm
scoped syntax:60 "Ref " stlcTy:61 : stlcTy
scoped syntax:60 "ref " stlcTm:61 : stlcTm
scoped syntax:60 "loc " stlcTm:61 : stlcTm
scoped syntax:60 "!" stlcTm:61 : stlcTm
scoped syntax:55 stlcTm:56 " ; " stlcTm:55 : stlcTm

scoped syntax stlcCtx " / " term:max " ⊢ " stlcTm " ⦂ " stlcTy : stlcQuoted

abbrev Tm.tseq t₁ t₂ :=
  Tm.app (.abs "X" .unit t₂) t₁

namespace Elab

open StlcCommon
open Lean Meta Elab Term

def language : Language where
  tyType := ``Ty
  tmType := ``Tm
  arrowCtor := ``Ty.arrow
  varCtor := ``Tm.var
  appCtor := ``Tm.app
  absCtor := ``Tm.abs
  -- defined later
  subst := `STLCRef.subst
  hasType := `STLCRef.HasType

def extendedTyHandler : TyElabHandler :=
  fun recur k T => do
    match T with
    | `(stlcTy| Nat) =>
        return mkConst ``Ty.nat
    | `(stlcTy| Unit) =>
        return mkConst ``Ty.unit
    | `(stlcTy| Ref $τ:stlcTy) => do
        let τ ← recur τ
        return mkApp (mkConst ``Ty.ref) τ
    | _ => k T

def tyHandlers : TyElabHandler :=
  extendedTyHandler.orElse (commonTyHandler language)

partial def elabTy : TyElab :=
  tyHandlers elabTy <| unsupportedTy language

def extendedTmHandler : TmElabHandler :=
  fun recur k Γ free t => do
    match t with
    | `(stlcTm| $n:num) => do
        return (mkApp (mkConst ``Tm.const) (mkNatLit n.getNat), free )

    | `(stlcTm| Nat) => do
        throwError "`Nat` is not a valid term."

    | `(stlcTm| succ $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.succ) t, free)

    | `(stlcTm| pred $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.pred) t, free)

    | `(stlcTm| $t₁:stlcTm * $t₂:stlcTm) => do
        let (t₁, free) ← recur Γ free t₁
        let (t₂, free) ← recur Γ free t₂
        return (mkApp2 (mkConst ``Tm.mult) t₁ t₂, free)

    | `(stlcTm| if0 $c:stlcTm then $t:stlcTm else $e:stlcTm) => do
        let (c, free) ← recur Γ free c
        let (t, free) ← recur Γ free t
        let (e, free) ← recur Γ free e
        return (mkApp3 (mkConst ``Tm.ite0) c t e, free)

    | `(stlcTm| Unit) => do
        throwError "`Unit` is not a valid term."

    | `(stlcTm| unit) => do
        return (mkConst ``Tm.unit, free)

    | `(stlcTm| ref $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.ref) t, free)

    | `(stlcTm| !$t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.deref) t, free)

    | `(stlcTm| loc $n:num) => do
        return (mkApp (mkConst ``Tm.loc) (mkNatLit n.getNat), free )

    | `(stlcTm| $t₁:stlcTm := $t₂:stlcTm) => do
        let (t₁, free) ← recur Γ free t₁
        let (t₂, free) ← recur Γ free t₂
        return (mkApp2 (mkConst ``Tm.assign) t₁ t₂, free)

    | `(stlcTm| $t₁:stlcTm ; $t₂:stlcTm) => do
        let (t₁, free) ← recur Γ free t₁
        let (t₂, free) ← recur Γ free t₂
        return (mkApp2 (mkConst ``Tm.tseq) t₁ t₂, free)

    | _ => k Γ free t

def tmHandlers : TmElabHandler :=
  extendedTmHandler.orElse (commonTmHandler language elabTy)

partial def elabTm : TmElab :=
  tmHandlers elabTm unsupportedTm

def elabCtx : CtxElab := elabCtxCommon language elabTy

-- `HasType` takes the store typing as an extra first argument,
-- so we build typing judgments here instead of in `elabQuoted`.
def mkHasType (δ Γ t T : Expr) : TermElabM Expr := do
  let some hasType ← resolveId? (mkIdent language.hasType)
    | throwError "unknown declaration `{language.hasType}`"
  return mkApp4 hasType δ Γ t T

@[scoped term_elab StlcCommon.bracket]
def elabBracket : TermElab :=
  fun stx expectedType? => do
    match stx with
    | `(<{ $Γ:stlcCtx / $δ:term ⊢ $t:stlcTm ⦂ $T:stlcTy }>) => do
        let (Γ, scope) ← elabCtx Γ
        let (t, _) ← elabTm scope [] t
        let T ← elabTy T
        let δ ← elabTermEnsuringType δ (mkApp (mkConst ``List [levelZero]) (mkConst ``Ty))
        mkHasType δ Γ t T
    | `(<{ $_:stlcCtx ⊢ $_:stlcTm ⦂ $_:stlcTy }>) =>
        throwError "typing judgments need a store typing: write `Γ / δ ⊢ t ⦂ τ`"
    | `(<{ $q:stlcQuoted }>) =>
        elabQuoted language elabTy elabTm elabCtx q expectedType?
    | _ => throwUnsupportedSyntax

end Elab

open scoped Elab

namespace Delab

open StlcCommon Elab Delab
open Lean PrettyPrinter Delaborator

@[app_unexpander Ty.nat]
private def Ty.unexpandNat : Unexpander
  | stx => do
    let Nat := mkObjectIdentFrom stx "Nat"
    let T ← `(stlcTy| $Nat:ident)
    `(<{ $T:stlcTy }>)

@[app_unexpander Ty.unit]
private def Ty.unexpandUnit : Unexpander
  | stx => do
    let Unit := mkObjectIdentFrom stx "Unit"
    let T ← `(stlcTy| $Unit:ident)
    `(<{ $T:stlcTy }>)

@[app_unexpander Ty.arrow]
private def Ty.unexpandArrow : Unexpander := Delab.unexpandArrow

@[app_unexpander Ty.ref]
private def Ty.unexpandRef : Unexpander
  | `($_ $T) => do
      let T' := getTy T
      `(<{ Ref $T':stlcTy }>)
  | _ => throw ()

private def reservedNames : String → Bool
  | "Nat" | "Unit" | "succ" | "pred"
  | "if0" | "ref" | "loc" | "Ref"
  | "unit" => true
  | _ => false

@[app_unexpander Tm.var]
private def Tm.unexpandVar : Unexpander := Delab.unexpandVar reservedNames ``Tm.var

@[app_delab Tm.var]
private def Tm.delabVar : Delab := Delab.delabVar ``Tm.var

@[app_unexpander Tm.app]
private def Tm.unexpandApp : Unexpander := Delab.unexpandApp

@[app_unexpander Tm.abs]
private def Tm.unexpandAbs : Unexpander := Delab.unexpandAbs

@[app_unexpander Tm.const]
private def Tm.unexpandConst : Unexpander
  | `($_ $n:num) => `(<{ $n:num }>)
  | _ => throw ()

@[app_unexpander Tm.succ]
private def Tm.unexpandSucc : Unexpander
  | stx@`($_ $t) => do
      let succ := mkObjectIdentFrom stx "succ"
      let t' := getTm t
      `(<{ $succ:ident $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.pred]
private def Tm.unexpandPred : Unexpander
  | stx@`($_ $t) => do
      let pred := mkObjectIdentFrom stx "pred"
      let t' := getTm t
      `(<{ $pred:ident $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.mult]
private def Tm.unexpandMult : Unexpander
  | `($_ $t₁ $t₂) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{ $t₁':stlcTm * $t₂':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.tseq]
private def Tm.unexpandTseq : Unexpander
  | `($_ $t₁ $t₂) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{ $t₁':stlcTm ; $t₂':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.ite0]
private def Tm.unexpandIte0 : Unexpander
  | `($_ $c $t $e) => do
      let c' := getTm c
      let t' := getTm t
      let e' := getTm e
      `(<{ if0 $c':stlcTm then $t':stlcTm else $e':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.unit]
private def Tm.unexpandUnit : Unexpander
  | stx => do
      let unit := mkObjectIdentFrom stx "unit"
      let t ← `(stlcTm| $unit:ident)
      `(<{ $t:stlcTm }>)

@[app_unexpander Tm.assign]
private def Tm.unexpandAssign : Unexpander
  | `($_ $t₁ $t₂) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{ $t₁':stlcTm := $t₂':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.ref]
private def Tm.unexpandRef : Unexpander
  | `($_ $t₁) => do
      let t₁' := getTm t₁
      `(<{ ref $t₁':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.deref]
private def Tm.unexpandDeref : Unexpander
  | `($_ $t₁) => do
      let t₁' := getTm t₁
      `(<{ !$t₁':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.loc]
private def Tm.unexpandLoc : Unexpander
  | `($_ $n:num) => `(<{ loc $n:num }>)
  | _ => throw ()

end Delab
--  END DETAILS

--  Intuitively:
--  - `ref t` (formally, `ref t`) allocates a new reference cell with the
--    value `τ` and reduces to the location of the newly allocated cell;
--  - `!t` (formally, `deref t`) reduces to the contents of the cell
--    referenced by `τ`;
--  - `t₁ := t₂` (formally, `assign t₁ t₂`) assigns `t₂` to the cell
--    referenced by `t₁`; and
--  - `l` (formally, `loc l`) is a reference to the cell at location `l`.
--    We'll discuss locations later.
--
--  In informal examples, we'll also freely use the extensions of the STLC
--  developed in the MoreStlc chapter; however, to keep the proofs small,
--  we won't bother formalizing them again here. (It would be easy to do
--  so, since there are no very interesting interactions between those
--  features and references.)

--  ### Typing (Preview)

--  Informally, the typing rules for allocation, dereferencing, and
--  assignment look roughly like this:
--
--            Γ ⊢ t₁ ⦂ τ₁
--      ---------------------  (ref)
--        Γ ⊢ ref t₁ ⦂ Ref τ₁
--
--            Γ ⊢ t₁ ⦂ Ref τ₁
--      ---------------------  (deref)
--           Γ ⊢ !t₁ ⦂ τ₁
--
--            Γ ⊢ t₁ ⦂ Ref τ₂
--            Γ ⊢ t₂ ⦂ τ₂
--      ---------------------  (assign)
--      Γ ⊢ t₁ := t₂ ⦂ Unit
--
--  The rule for locations will require a bit more machinery, and this will
--  motivate some changes to the other rules; we'll come back to this
--  later.

--  ### Values and Substitution

--  Besides abstractions, numbers, and the unit value, we have one new type
--  of value: locations.
--
--  A location is a concrete pointer value — think of it like an address in
--  memory. Locations should never be written directly by programmers; they
--  are used to keep track of the intermediate states of programs involving
--  references. In particular, the result of a `ref` expression is a
--  location.

inductive Tm.IsValue : Tm → Prop :=
  | abs : forall x τ₂ t₁,
      IsValue <{λx : τ₂. t₁}>
  | nat : forall (n : Nat),
      IsValue (.const n)
  | unit :
      IsValue <{ unit }>
  | loc_ : forall (l : Nat),
      IsValue (.loc l)

attribute [StlcRefEval] Tm.IsValue.abs Tm.IsValue.nat Tm.IsValue.unit Tm.IsValue.loc_

--  We write `loc_` rather than `loc` because `loc` is a keyword introduced
--  by the `<{ ... }>` notation for references; the trailing underscore
--  avoids a clash when naming this case in `induction`/ `cases`. The same
--  applies to `ref_` below.
--
--  Extending substitution to handle the new syntax of terms is
--  straightforward: substituting into a pointer leaves it unchanged.

def subst (x : String) (s : Tm) (t : Tm) : Tm :=
  match t with
  -- pure STLC
  | .var y =>
      if x = y then s else t
  | .abs y τ t₁ =>
      if x = y then t else <{ λ y : τ . [x := s] t₁ }>
  | .app t₁ t₂ =>
      <{ ([x := s] t₁) ([x := s] t₂) }>
  -- numbers
  | .const _ =>
      t
  | .succ t₁ =>
      <{ succ ([x := s] t₁) }>
  | .pred t₁ =>
      <{ pred ([x := s] t₁) }>
  | .mult t₁ t₂ =>
      <{ ([x := s] t₁) * ([x := s] t₂) }>
  | .ite0 t₁ t₂ t₃ =>
      <{
        if0 [x := s] t₁
        then [x := s] t₂
        else [x := s] t₃
      }>
  -- unit
  | .unit => <{ unit }>
  -- references
  | .ref t₁ =>  <{ ref ([x := s] t₁) }>
  | .deref t₁ =>  <{ !([x := s] t₁) }>
  | .loc n => .loc n
  | .assign t₁ t₂ =>
      <{ ([x := s] t₁) := ([x := s] t₂) }>

--  THE FOLLOWING DETAILS CAN BE SKIPPED (Notation encoding)
open Lean PrettyPrinter in
@[app_unexpander subst]
def unexpandSubst : Unexpander := StlcCommon.Delab.unexpandSubst
--  END DETAILS

--  ## Pragmatics

--  ### Side Effects and Sequencing

--  The fact that we've chosen the result of an assignment expression to be
--  the trivial value `unit` allows a nice abbreviation for *sequencing*.
--  For example, we can write

--  R:=succ(!R); !R

--  as an abbreviation for

--  (λX:Unit. !R) (R:=succ(!R))

--  This has the effect of reducing two expressions in order and returning
--  the value of the second. Restricting the type of the first expression
--  to `Unit` helps the typechecker to catch some silly errors by
--  permitting us to throw away the first value only if it is really
--  guaranteed to be trivial.
--
--  Notice that, if the second expression is also an assignment, then the
--  type of the whole sequence will be `Unit`, so we can validly place it
--  to the left of another `;` to build longer sequences of assignments:

--  R:=succ(!R); R:=succ(!R); R:=succ(!R); R:=succ(!R); !R

--  Formally, we introduce sequencing as a *derived form* `tseq` that
--  expands into an abstraction and an application.

sf_recall
  abbrev Tm.tseq (t₁ t₂ : Tm) : Tm :=
    Tm.app (.abs "X" .unit t₂) t₁

--  We also give it its own sequencing notation, using semi-colon.

/-- info: <{ R := succ (!R) ; !R }> : Tm -/
#guard_msgs in
#check Tm.tseq <{R := succ (!R)}> <{!R}>

--  ### References and Aliasing

--  It is important to bear in mind the difference between the *reference*
--  that is bound to some variable `r` and the *cell* in the store that is
--  pointed to by this reference.
--
--  If we make a copy of `r`, for example by binding its value to another
--  variable `s`, what gets copied is only the reference, not the contents
--  of the cell itself.
--
--  For example, after reducing
--
--      let R = ref 4 in
--      let S = R in
--      S := 82;
--      (!R)+1
--
--  the cell referenced by `R` will contain the value `82`, while the
--  result of the whole expression will be `83`. The references `R` and `S`
--  are said to be *aliases* for the same cell.
--
--  The possibility of aliasing can make programs with references quite
--  tricky to reason about. For example, the expression
--
--      R := 4; R := !S
--
--  assigns `4` to `R` and then immediately overwrites it with `S`'s
--  current value; this has exactly the same effect as the single
--  assignment
--
--      R := !S
--
--  *unless* we happen to do it in a context where `R` and `S` are aliases
--  for the same cell!
--
--      let R = ref 0 in
--      let S = R in
--      R := 4; R := !S

--  ### Shared State

--  Of course, aliasing is also a large part of what makes references
--  useful. In particular, it allows us to set up "implicit communication
--  channels" — shared state — between different parts of a program. For
--  example, suppose we define a reference cell and two functions that
--  manipulate its contents:
--
--      let C = ref 0 in
--      let Incc = λ_:Unit. (C := succ (!C); !C) in
--      let Decc = λ_:Unit. (C := pred (!C); !C) in
--        ...
--
--  Note that, since their argument types are `Unit`, the arguments to the
--  abstractions in the definitions of `Incc` and `Decc` are not providing
--  any useful information to the bodies of these functions (using the
--  wildcard `_` as the name of the bound variable is a reminder of this).
--  Instead, the purpose of these abstractions is to "slow down" the
--  execution of the function bodies. Since function abstractions are
--  values, the two `let`s are executed simply by binding these functions
--  to the names `Incc` and `Decc`, rather than by actually incrementing or
--  decrementing `C`. Later, each call to one of these functions results in
--  its body being executed once and performing the appropriate mutation on
--  `C`. Such functions are often called *thunks*.
--
--  In the context of these declarations, calling `Incc` results in changes
--  to `C` that can be observed by calling `Decc`. For example, if we
--  replace the `...` with `(Incc unit; Incc unit; Decc
--  unit)`, the result
--  of the whole program will be `1`.

--  ### Objects

--  We can go a step further and write a *function* that creates `C`,
--  `Incc`, and `Decc`, packages `Incc` and `Decc` together into a record,
--  and returns this record:

--  Newcounter =
--    λ_:Unit.
--        let C = ref 0 in
--        let Incc = λ_:Unit. (C := succ (!C); !C) in
--        let Decc = λ_:Unit. (C := pred (!C); !C) in
--        {i=Incc, d=Decc}

--  Now, each time we call `Newcounter`, we get a new record of functions
--  that share access to the same storage cell `C`. The caller of
--  `Newcounter` can't get at this storage cell directly, but can affect it
--  indirectly by calling the two functions. In other words, we've created
--  a simple form of *object*.

--  let C₁ = newcounter unit in
--  let C₂ = newcounter unit in
--  // we've allocated two separate storage cells now!
--  let R₁ = C₁.i unit in
--  let R₂ = C₂.i unit in
--  R₂  // yields 1, not 2!

--  ### Exercise (1 star): store_draw (Manually graded) ⭐

--  Draw (on paper) the contents of the store at the point in execution
--  where the first two `let`s have finished and the third one is about to
--  begin.

--  ### References to Compound Types

--  A reference cell need not contain just a number: the primitives we've
--  defined above allow us to create references to values of any type,
--  including functions. For example, we can use references to functions to
--  give a(n inefficient) implementation of arrays of numbers as follows.
--
--  Write `NatArray` for the type `Ref (Nat→Nat)`.
--
--  Recall the `Equal` function from the MoreStlc chapter:
--
--      Equal =
--        fix
--          (λEq:Nat→Nat→Bool.
--              λM:Nat. λN:Nat.
--                if M=0 then iszero n
--                else if N=0 then false
--                else Eq (pred m) (pred n))
--
--  To build a new array, we allocate a reference cell and fill it with a
--  function that, when given an index, always returns `0`.
--
--      Newarray = λ_:Unit. ref (λN:Nat.0)
--
--  To look up an element of an array, we apply the function to the desired
--  index.
--
--      Lookup = λA:NatArray. λN:Nat. (!A) N
--
--  The interesting part of the encoding is the `Update` function. It takes
--  an array, an index, and a new value to be stored at that index, and it
--  does its job by creating (and storing in the reference) a new function
--  that, when it is asked for the value at this very index, returns the
--  new value that was given to `Update`, while on all other indices it
--  passes the lookup to the function that was previously stored in the
--  reference.

--  Update = λA:NatArray. λM:Nat. λV:Nat.
--    let Oldf = !A in
--    A := (λN:Nat. if Equal M N then V else Oldf N);

--  References to values containing other references can also be very
--  useful, allowing us to define data structures such as mutable lists and
--  trees.

--  ### Exercise (2 stars): compact_update (Manually graded) ⭐⭐

--  If we defined `Update` more compactly like this
--
--      Update = λA:NatArray. λM:Nat. λV:Nat.
--          A := (λN:Nat. if Equal M N then V else (!A) N);
--
--  would it behave the same?

--  No: calls to `Lookup` with any index other than the one given to
--  `Update` will now diverge. The point is that we need to make sure we
--  look up the value stored in `A` *before* we overwrite it with the new
--  function. Otherwise, when we get around to doing the lookup, we will
--  find the new function, not the original one.

--  ### Null References

--  There is one final significant difference between our references and
--  C-style mutable variables: in C-like languages, variables holding
--  pointers into the heap may sometimes have the value `NULL`.
--  Dereferencing such a "null pointer" is an error, and results either in
--  a clean exception (Java and C#) or in arbitrary and possibly insecure
--  behavior (C and relatives like C++). Null pointers cause significant
--  trouble in C-like languages: the fact that any pointer might be null
--  means that any dereference operation in the program can potentially
--  fail.
--
--  Even in ML-like languages, there are sometimes situations where we may
--  or may not have a valid pointer in our hands. Fortunately, there is no
--  need to extend the basic mechanisms of references to represent such
--  situations: the sum types introduced in the MoreStlc chapter already
--  give us what we need.
--
--  First, we can use sums to build an analog of the `option` types
--  introduced in the Lists chapter of *Logical Foundations*. Define
--  `Option τ` to be an abbreviation for `Unit + τ`.
--
--  Then a "nullable reference to a `τ`" is simply an element of the type
--  `Option (Ref τ)`.

--  ### Garbage Collection

--  A last issue that we should mention before we move on with formalizing
--  references is storage *de*-allocation. We have not provided any
--  primitives for freeing reference cells when they are no longer needed.
--  Instead, like many modern languages (including OCaml, Haskell, Java,
--  etc.), we rely on the run-time system to perform *garbage collection*,
--  automatically identifying and reusing cells that can no longer be
--  reached by the program.
--
--  This is *not* just a question of taste in language design: it is
--  extremely difficult to achieve type safety in the presence of an
--  explicit deallocation operation; only the Rust language has made this
--  practical, at the cost of significantly constraining the creation and
--  use of aliases.
--
--  One reason for this difficulty is the familiar *dangling reference*
--  problem: we allocate a cell holding a number, save a reference to it in
--  some data structure, use it for a while, then deallocate it and
--  allocate a new cell holding a boolean, possibly reusing the same
--  storage. Now we can have two names for the same storage cell — one with
--  type `Ref Nat` and the other with type `Ref Bool`.

--  ### Exercise (2 stars): type_safety_violation (Manually graded) ⭐⭐

--  Show how this can lead to a violation of type safety.

--  Suppose the language provides a primitive `free` that takes a reference
--  cell as argument and releases its storage so that (say) the very next
--  allocation of a reference cell will obtain the same piece of memory.
--  Then the program

--  let R = ref 0 in
--      let S = R in
--      free R;
--      let T = ref true in
--      T := false;
--      succ (!S)

--  will reduce to the stuck term `succ false`. Note that aliasing plays a
--  crucial role here in setting up the problem, since it prevents us from
--  detecting invalid deallocations by simply making `free r` illegal if
--  the variable `R` appears free in the remainder of the expression.
--
--  This sort of example is easy to mimic in a language like C with manual
--  memory management (our `ref` constructor corresponds to C's `malloc`,
--  our `free` to a simplified version of C's `free`).

--  ## Operational Semantics

--  ### Locations

--  The most subtle aspect of the treatment of references appears when we
--  consider how to formalize their operational behavior. One way to see
--  why is to ask, "What should be the *values* of type `Ref τ`?" The
--  crucial observation that we need to take into account is that reducing
--  a `ref` operator should *do* something — namely, allocate some storage
--  — and the result of the operation should be a reference to this
--  storage.
--
--  What, then, is a reference?
--
--  The run-time store in most programming-language implementations is
--  essentially just a big array of bytes. The run-time system keeps track
--  of which parts of this array are currently in use. When we need to
--  allocate a new reference cell, we allocate a large enough segment from
--  the free region of the store (4 bytes for integer cells, 8 bytes for
--  cells storing `Float`s, etc.), record somewhere that it is being used,
--  and return the index (typically, a 32- or 64-bit integer) of the start
--  of the newly allocated region. These indices are references.
--
--  For present purposes, there is no need to be quite so concrete. We can
--  think of the store as an array of *values*, rather than an array of
--  bytes, abstracting away from the different sizes of the run-time
--  representations of different values. A reference, then, is simply an
--  index into the store. (If we like, we can even abstract away from the
--  fact that these indices are numbers, but for purposes of formalization
--  in Lean it is convenient to use numbers.) We use the word *location*
--  instead of *reference* or *pointer* to emphasize this abstract quality.
--
--  Treating locations abstractly in this way will prevent us from modeling
--  the *pointer arithmetic* found in low-level languages such as C. This
--  limitation is intentional. While pointer arithmetic is occasionally
--  very useful, especially for implementing low-level services such as
--  garbage collectors, it cannot be tracked by most type systems: knowing
--  that location `n` in the store contains a `Float` doesn't tell us
--  anything useful about the type of location `n+4`. In C, pointer
--  arithmetic is a notorious source of type-safety violations.

--  ### Stores

--  Recall that, in the small-step operational semantics for Imp, the step
--  relation needed to carry along an auxiliary state in addition to the
--  program being executed. In the same way, once we have added reference
--  cells to the STLC, our step relation must carry along a store to keep
--  track of the contents of reference cells.
--
--  We could re-use the same functional representation we used for states
--  in Imp, but for carrying out the proofs in this chapter it is actually
--  more convenient to represent a store simply as a *list* of values. (The
--  reason we didn't use this representation before is that, in Imp, a
--  program could modify any location at any time, so states had to be
--  ready to map *any* variable to a value. However, in the STLC with
--  references, the only way to create a reference cell is with `ref t₁`,
--  which puts the value of `t₁` in a new reference cell and reduces to the
--  location of the newly created reference cell. When reducing such an
--  expression, we can just add a new reference cell to the end of the list
--  representing the store.)

abbrev Store := List Tm

--  We use `ρ[n]` to retrieve the value of the reference cell at location
--  `n` in the store `ρ`. Note that we must give a default value to `nth`
--  in case we try looking up an index which is too large. (In fact, we
--  never actually do this, but *proving* that we don't will require a bit
--  of work.)

open scoped MyGetElem
instance : MyGetElem Store Nat Tm where
  getElem ρ n := ρ.getD n <{unit}>

@[simp]
theorem Store_get_succ_tl (hd : Tm) (tl : Store) (n : Nat) :
  (hd :: tl)[n + 1] = tl[n] := by rfl

@[simp]
theorem Store_get_zero_hd (hd : Tm) (tl : Store) :
  (hd :: tl)[0] = hd := by rfl

--  To update the store, we use the `List.set` function, which replaces the
--  contents of a cell at a particular index.
--
--      def List.set : (l : List α) → (n : Nat) → (a : α) → List α
--        | cons _ as, 0,          b => cons b as
--        | cons a as, Nat.succ n, b => cons a (set as n b)
--        | nil,       _,          _ => nil
--
--  As might be expected, we will also need some technical lemmas; they are
--  straightforward to prove.

theorem Store_get_set_eq (ρ : Store) (l : Nat) (x : Tm)
  (h : l < ρ.length) :
  (ρ.set l x)[l] = x := by
  induction ρ generalizing l with
  | nil => simp_all
  | cons hd tl ih => cases l <;> simp_all

theorem Store_get_set_neq (l₁ l₂ : Nat) (t : Tm) (ρ : Store) :
  l₁ ≠ l₂ ->
  (ρ.set l₂ t)[l₁] = ρ[l₁] := by
  induction ρ generalizing l₁ l₂ with
  | nil => simp
  | cons hd tl ih => cases l₁ <;> cases l₂ <;> simp_all

--  ### Reduction

--  Next, we need to extend the operational semantics to take stores into
--  account. Since the result of reducing an expression will in general
--  depend on the contents of the store in which it is reduced, the
--  evaluation rules should take not just a term but also a store as
--  argument. Furthermore, since the reduction of a term can cause side
--  effects on the store, and these may affect the reduction of other terms
--  in the future, the reduction rules need to return a new store. Thus,
--  the shape of the single-step reduction relation needs to change from
--  `t ⟶ t'` to `t / ρ ⟶ t' / ρ'`, where `ρ` and `ρ'` are the starting and
--  ending states of the store.
--
--  To carry through this change, we first need to augment all of our
--  existing reduction rules with stores:
--
--                  v₂.IsValue
--      ---------------------------------- (appAbs)
--      (λx:τ₂.t₁) v₂ / ρ ⟶ [x:=v₂]t₁ / ρ
--
--                 t₁ / ρ ⟶ t₁' / ρ'
--      --------------------------------   (app₁)
--              t₁ t₂ / ρ ⟶ t₁' t₂ / ρ'
--
--                 v₁.IsValue
--                 t₂ / ρ ⟶ t₂' / ρ'
--      --------------------------------   (app₂)
--              v₁ t₂ / ρ ⟶ v₁ t₂' / ρ'
--
--  Note that the first rule here returns the store unchanged, since
--  function application, in itself, has no side effects. The other two
--  rules simply propagate side effects from premise to conclusion.
--
--  Now, the result of reducing a `ref` expression will be a fresh
--  location; this is why we included locations in the syntax of terms and
--  in the set of values. It is crucial to note that making this extension
--  to the syntax of terms does not mean that we intend *programmers* to
--  write terms involving explicit, concrete locations: such terms will
--  arise only as intermediate results during reduction. This may seem odd,
--  but it follows naturally from our design decision to represent the
--  result of every reduction step by a modified *term*. If we had chosen a
--  more "machine-like" model, e.g., with an explicit stack to contain
--  values of bound identifiers, then the idea of adding locations to the
--  set of allowed values might seem more obvious.
--
--  In terms of this expanded syntax, we can state reduction rules for the
--  new constructs that manipulate locations and the store. First, to
--  reduce a dereferencing expression `!t₁`, we must first reduce `t₁`
--  until it becomes a value:
--
--       t₁ / ρ ⟶ t₁' / ρ'
--      -------------------- (deref)
--      !t₁ / ρ ⟶ !t₁' / ρ'
--
--  Once `t₁` has finished reducing, we should have an expression of the
--  form `!l`, where `l` is some location. (A term that attempts to
--  dereference any other sort of value, such as a function or `unit`, is
--  erroneous, as is a term that tries to dereference a location that is
--  larger than the size ρ.length of the currently allocated store; the
--  reduction rules simply get stuck in this case. The type-safety
--  properties established below assure us that well-typed terms will never
--  misbehave in this way.)
--
--           l < ρ.length
--      ------------------------ (derefLoc)
--      !(loc l) / ρ ⟶ ρ[l] / ρ
--
--  Next, to reduce an assignment expression `t₁:=t₂`, we must first reduce
--  `t₁` until it becomes a value (a location), and then reduce `t₂` until
--  it becomes a value (of any sort):
--
--            t₁ / ρ ⟶ t₁' / ρ'
--      ------------------------------ (assign₁)
--      t₁ := t₂ / ρ ⟶ t₁' := t₂ / ρ'
--
--               v₁.IsValue
--            t₂ / ρ ⟶ t₂' / ρ'
--      ------------------------------ (assign₂)
--      v₁ := t₂ / ρ ⟶ v₁ := t₂' / ρ'
--
--  Once we have finished with `t₁` and `t₂`, we have an expression of the
--  form `l:=v`, which we execute by updating the store to make location
--  `l` contain `v`:
--
--                 v.IsValue
--               l < ρ.length
--      -------------------------------- (assign)
--      loc l := v / ρ ⟶ unit / [l:=v]ρ
--
--  The notation `[l:=v]ρ` means "the store that maps `l` to `v` and maps
--  all other locations to the same thing as `ρ`". Note that the term
--  resulting from this reduction step is just `unit`; the interesting
--  result is the updated store.
--
--  Finally, to reduce an expression of the form `ref t₁`, we first reduce
--  `t₁` until it becomes a value:
--
--          t₁ / ρ ⟶ t₁' / ρ'
--      -------------------------- (ref)
--      ref t₁ / ρ ⟶ ref t₁' / ρ'
--
--  Then, to reduce the `ref` itself, we choose a fresh location at the end
--  of the current store — i.e., location `ρ.length` — and yield a new
--  store that extends `ρ` with the new value `v`.
--
--                 v.IsValue
--      -------------------------------- (refValue)
--      ref v / ρ ⟶ loc ρ.length / ρ, v
--
--  The value resulting from this step is the newly allocated location
--  itself. (Formally, `ρ, v` means `ρ.concat v` — i.e., to add a new
--  reference cell to the store, we append it to the end.)
--
--  Note that these reduction rules do not perform any kind of garbage
--  collection: we simply allow the store to keep growing without bound as
--  reduction proceeds. This does not affect the correctness of the results
--  of reduction (after all, the definition of "garbage" is precisely parts
--  of the store that are no longer reachable and so cannot play any
--  further role in reduction), but it means that a naive implementation of
--  our evaluator might run out of memory where a more sophisticated
--  evaluator would be able to continue by reusing locations whose contents
--  have become garbage.
--
--  Here are the rules again, formally:

--  THE FOLLOWING DETAILS CAN BE SKIPPED (Notation)
section
set_option hygiene false in
local notation:40
  t:71 " / " ρ:41 " ⟶ " t':71 " / " ρ':41 =>
  Step (t, ρ) (t', ρ')
--  END DETAILS

inductive Step : Tm × Store → Tm × Store → Prop where
  -- pure STLC
  | appAbs {x : String} {τ₂ : Ty} {t₁ v₂ : Tm} {ρ : Store}
      (h : v₂.IsValue) :
      <{(λ x : τ₂ . t₁) v₂}> / ρ ⟶
      <{ [x := v₂] t₁ }> / ρ
  | app₁ {t₁ t₁' t₂ : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{t₁ t₂}> / ρ ⟶ <{t₁' t₂}> / ρ'
  | app₂ {v₁ t₂ t₂' : Tm} {ρ ρ' : Store}
      (h₁ : v₁.IsValue)
      (h₂ : t₂ / ρ ⟶ t₂' / ρ') :
      <{v₁ t₂}> / ρ ⟶ <{v₁ t₂'}> / ρ'
  -- numbers
  | succNat {n : Nat} {ρ : Store} :
      <{ succ ~(Tm.const n) }> / ρ ⟶ Tm.const (n + 1) / ρ
  | succ {t₁ t₁' : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ succ t₁ }> / ρ ⟶ <{ succ t₁' }> / ρ'
  | predConst {n : Nat} {ρ : Store} :
      <{ pred ~(Tm.const n) }> / ρ ⟶ Tm.const (n - 1) / ρ
  | pred {t₁ t₁' : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ pred t₁ }> / ρ ⟶ <{ pred t₁' }> / ρ'
  | multConst {n₁ n₂ : Nat} {ρ : Store} :
      <{ ~(Tm.const n₁) * ~(Tm.const n₂) }> / ρ ⟶
      Tm.const (n₁ * n₂) / ρ
  | mult₁ {t₁ t₁' t₂ : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ t₁ * t₂ }> / ρ ⟶ <{ t₁' * t₂ }> / ρ'
  | mult₂ {v₁ t₂ t₂' : Tm} {ρ ρ' : Store}
      (h₁ : v₁.IsValue)
      (h₂ : t₂ / ρ ⟶ t₂' / ρ') :
      <{ v₁ * t₂ }> / ρ ⟶ <{ v₁ * t₂' }> / ρ'
  | if0Step {t₁ t₁' t₂ t₃ : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ if0 t₁ then t₂ else t₃ }> / ρ ⟶
      <{ if0 t₁' then t₂ else t₃ }> / ρ'
  | if0Zero {t₂ t₃ : Tm} {ρ : Store} :
      <{ if0 0 then t₂ else t₃ }> / ρ ⟶ t₂ / ρ
  | if0Nonzero {n : Nat} {t₂ t₃ : Tm} {ρ : Store} :
      <{ if0 ~(Tm.const (n + 1)) then t₂ else t₃ }> / ρ ⟶
      t₃ / ρ
  -- references
  | refValue {v : Tm} {ρ : Store}
      (h : v.IsValue) :
      <{ ref v }> / ρ ⟶ Tm.loc ρ.length / ρ.concat v
  | ref_ {t₁ t₁' : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ ref t₁ }> / ρ ⟶ <{ ref t₁' }> / ρ'
  | derefLoc {l : Nat} {ρ : Store}
      (h : l < ρ.length) :
      <{ !~(Tm.loc l) }> / ρ ⟶ ρ[l] / ρ
  | deref {t₁ t₁' : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ !t₁ }> / ρ ⟶ <{ !t₁' }> / ρ'
  | assign {v : Tm} {l : Nat} {ρ : Store}
      (h₁ : v.IsValue)
      (h₂ : l < ρ.length) :
      <{ ~(Tm.loc l) := v }> / ρ ⟶ <{ unit }> / ρ.set l v
  | assign₁ {t₁ t₁' t₂ : Tm} {ρ ρ' : Store}
      (h : t₁ / ρ ⟶ t₁' / ρ') :
      <{ t₁ := t₂ }> / ρ ⟶ <{ t₁' := t₂ }> / ρ'
  | assign₂ {v₁ t₂ t₂' : Tm} {ρ ρ' : Store}
      (h₁ : v₁.IsValue)
      (h₂ : t₂ / ρ ⟶ t₂' / ρ') :
      <{ v₁ := t₂ }> / ρ ⟶ <{ v₁ := t₂' }> / ρ'
end

attribute [StlcRefEval] Step.appAbs Step.app₁ Step.app₂
    Step.succ Step.succNat Step.pred Step.predConst
    Step.multConst Step.mult₁ Step.mult₂
    Step.if0Step Step.if0Zero Step.if0Nonzero
    Step.refValue Step.ref_ Step.derefLoc Step.deref Step.assign
    Step.assign₁ Step.assign₂

--  THE FOLLOWING DETAILS CAN BE SKIPPED (Notation)
scoped notation:40
  t:71 " / " ρ:41 " ⟶ " t':71 " / " ρ':41 =>
  Step (t, ρ) (t', ρ')
scoped notation:40
  t:71 " / " ρ:41 " ⟶* " t':71 " / " ρ':41 =>
  Multi Step (t, ρ) (t', ρ')
--  END DETAILS

--  ## Typing

--  The contexts assigning types to free variables are exactly the same as
--  for the STLC: partial maps from identifiers to types.

abbrev Context := PartialMap String Ty

--  ### Store typings

--  Having extended our syntax and reduction rules to accommodate
--  references, our last job is to write down typing rules for the new
--  constructs (and, of course, to check that these rules are sound!).
--
--  Naturally, the key question is, "What is the type of a location?"
--
--  First of all, notice that this question doesn't arise when typechecking
--  terms that programmers actually write. Concrete location constants
--  arise only in terms that are the intermediate results of reduction;
--  they are not in the language that programmers write. So we only need to
--  determine the type of a location when we're in the middle of a
--  reduction sequence, e.g., trying to apply the progress or preservation
--  lemmas. Thus, even though we normally think of typing as a *static*
--  program property, it makes sense for the typing of locations to depend
--  on the *dynamic* progress of the program too.
--
--  As a first try, note that when we reduce a term containing concrete
--  locations, the type of the result depends on the contents of the store
--  that we start with. For example, if we reduce the term `!(loc 1)` in
--  the store `unit, unit`, the result is `unit`; if we reduce the same
--  term in the store `unit, λX:Unit.X`, the result is `λX:Unit.X`. With
--  respect to the former store, the location `1` has type `Unit`, and with
--  respect to the latter it has type `Unit→Unit`. This observation leads
--  us immediately to a first attempt at a typing rule for locations:
--
--       Γ ⊢ ρ[l] : τ₁
--      ------------------
--      Γ ⊢ loc l : Ref τ₁
--
--  But where does `ρ` come from?
--
--  That is, to find the type of a location `l`, we look up the current
--  contents of `l` in the store and calculate the type `τ₁` of the
--  contents. The type of the location is then `Ref τ₁`.
--
--  Having begun in this way, we need to go a little further to reach a
--  consistent state. In effect, by making the type of a term depend on the
--  store, we have changed the typing relation from a three-place relation
--  (between contexts, terms, and types) to a four-place relation (between
--  contexts, *stores*, terms, and types). Since the store is, intuitively,
--  part of the context in which we calculate the type of a term, let's
--  write this four-place relation with the store to the left of the
--  turnstile: `Γ; ρ ⊢ t : τ`. Our rule for typing references now has the
--  form
--
--       Γ; ρ ⊢ ρ[l] : τ₁
--      ---------------------
--      Γ; ρ ⊢ loc l : Ref τ₁
--
--  and all the rest of the typing rules in the system are extended
--  similarly with stores. (The other rules do not need to do anything
--  interesting with their stores — just pass them from premise to
--  conclusion.)
--
--  However, this rule will not quite do. For one thing, typechecking is
--  rather inefficient, since calculating the type of a location `l`
--  involves calculating the type of the current contents `v` of `l`. If
--  `l` appears many times in a term `τ`, we will re-calculate the type of
--  `v` many times in the course of constructing a typing derivation for
--  `τ`. Worse, if `v` itself contains locations, then we will have to
--  recalculate *their* types each time they appear. Worse yet, the
--  proposed typing rule for locations may not allow us to derive anything
--  at all if the store contains a *cycle*. For example, there is no finite
--  typing derivation for the location `0` with respect to this store:

--  λX:Nat. (!(loc 1)) X, λX:Nat. (!(loc 0)) X

--  ### Exercise (3 stars): cyclic_store (Manually graded) ⭐⭐⭐

--  Can you find a term whose reduction will create this particular cyclic
--  store?

theorem cyclic_store:
  ∃ t,
    t / [] ⟶*
    <{ unit }> / (<{ λX:Nat. (!(loc 1)) X }> :: <{ λX:Nat. (!(loc 0)) X }> :: []) := by
  exists <{
    (λR₀ : Ref (Nat → Nat).
      (λR₁ : Ref (Nat → Nat).
        R₀ := (λX:Nat. (!R₁) X))
      (ref (λX:Nat. (!R₀) X)))
    (ref (λX:Nat. X)) }>
    -- `let R₀ : Ref (Nat → Nat) = ref (λX:Nat. X) in`
    -- `let R₁ : Ref (Nat → Nat) = ref (λX:Nat. (!R₀) X) in`
    -- `R₀ := (λX:Nat. (!R₁) X)`
  repeat
    apply Multi.step
    solve_by_elim using StlcRefEval
  apply Multi.refl

--  (End of exercise)

--  These problems arise from the fact that our proposed typing rule for
--  locations requires us to recalculate the type of a location every time
--  we mention it in a term. But this, intuitively, should not be
--  necessary. After all, when a location is first created, we know the
--  type of the initial value that we are storing into it. Suppose we are
--  willing to enforce the invariant that the type of the value contained
--  in a given location *never changes*; that is, although we may later
--  store other values into this location, those other values will always
--  have the same type as the initial one. In other words, we always have
--  in mind a single, definite type for every location in the store, which
--  is fixed when the location is allocated. Then these intended types can
--  be collected together as a *store typing* — a finite function mapping
--  locations to types.
--
--  As with the other type systems we've seen, this conservative typing
--  restriction on allowed updates means that we will rule out as ill-typed
--  some programs that could reduce perfectly well without getting stuck.
--
--  Just as we did for stores, we will represent a store type simply as a
--  list of types: the type at index `i` records the type of the values
--  that we expect to be stored in cell `i`.

abbrev StoreTy := List Ty

open scoped MyGetElem
instance : MyGetElem StoreTy Nat Ty where
  getElem δ n := δ.getD n <{Unit}>

@[simp]
theorem StoreTy_get_succ_tl (hd : Ty) (tl : StoreTy) (n : Nat) :
  (hd :: tl)[n + 1] = tl[n] := by rfl

@[simp]
theorem StoreTy_get_zero_hd (hd : Ty) (tl : StoreTy) :
  (hd :: tl)[0] = hd := by rfl

--  Suppose we are given a store typing `δ` describing the store `ρ` in
--  which some term `τ` will be reduced. Then we can use `δ` to calculate
--  the type of the result of `τ` without ever looking directly at `ρ`. For
--  example, if `δ` is `Unit, Unit→Unit`, then we can immediately infer
--  that `!(loc 1)` has type `Unit→Unit`. More generally, the typing rule
--  for locations can be reformulated in terms of store typings like this:
--
--           l < δ.length
--      -----------------------
--      Γ; δ ⊢ loc l : Ref δ[l]
--
--  That is, as long as `l` is a valid location, we can compute the type of
--  `l` just by looking it up in `δ`. Typing is again a four-place
--  relation, but it is parameterized on a store *typing* rather than a
--  concrete store. The rest of the typing rules are analogously augmented
--  with store typings.

--  ### The Typing Relation

--  We can now formalize the typing relation for the STLC with references.
--  Here, again, are the rules we're adding to the base STLC (with numbers
--  and `Unit`):
--
--           l < δ.length
--      -----------------------  (loc)
--      Γ; δ ⊢ loc l : Ref δ[l]
--
--          Γ; δ ⊢ t₁ : τ₁
--      ----------------------   (ref)
--      Γ; δ ⊢ ref t₁ : Ref τ₁
--
--        Γ; δ ⊢ t₁ : Ref τ₁
--        ------------------     (deref)
--        Γ; δ ⊢ !t₁ : τ₁
--
--        Γ; δ ⊢ t₁ : Ref τ₂
--          Γ; δ ⊢ t₂ : τ₂
--      ----------------------   (assign)
--      Γ; δ ⊢ t₁ := t₂ : Unit

inductive HasType (δ : StoreTy) : Context → Tm → Ty → Prop where
  -- pure STLC
  | var {Γ : Context} {x : String} {τ₁ : Ty}
      (h : Γ[x] = some τ₁) :
      <{ Γ / δ ⊢ ~(Tm.var x) ⦂ τ₁ }>
  | abs {Γ : Context} {x : String} {τ₁ τ₂ : Ty} {t₁ : Tm}
      (h : <{ x ↦ τ₂ ; Γ / δ ⊢ t₁ ⦂ τ₁ }>) :
      <{ Γ / δ ⊢ λ x : τ₂ . t₁ ⦂ τ₂ → τ₁ }>
  | app {Γ : Context} {τ₁ τ₂ : Ty} {t₁ t₂ : Tm}
      (h₁ : <{ Γ / δ ⊢ t₁ ⦂ τ₂ → τ₁ }>)
      (h₂ : <{ Γ / δ ⊢ t₂ ⦂ τ₂ }>) :
      <{ Γ / δ ⊢ t₁ t₂ ⦂ τ₁ }>
  -- numbers
  | const {Γ : Context} {n : Nat} :
      <{ Γ / δ ⊢ ~(Tm.const n) ⦂ Nat }>
  | succ {Γ : Context} {t₁ : Tm}
      (h : <{ Γ / δ ⊢ t₁ ⦂ Nat }>) :
      <{ Γ / δ ⊢ succ t₁ ⦂ Nat }>
  | pred {Γ : Context} {t₁ : Tm}
      (h : <{ Γ / δ ⊢ t₁ ⦂ Nat }>) :
      <{ Γ / δ ⊢ pred t₁ ⦂ Nat }>
  | mult {Γ : Context} {t₁ t₂ : Tm}
      (h₁ : <{ Γ / δ ⊢ t₁ ⦂ Nat }>)
      (h₂ : <{ Γ / δ ⊢ t₂ ⦂ Nat }>) :
      <{ Γ / δ ⊢ t₁ * t₂ ⦂ Nat }>
  | ite0 {Γ : Context} {t₁ t₂ t₃ : Tm} {τ : Ty}
      (h₁ : <{ Γ / δ ⊢ t₁ ⦂ Nat }>)
      (h₂ : <{ Γ / δ ⊢ t₂ ⦂ τ }>)
      (h₃ : <{ Γ / δ ⊢ t₃ ⦂ τ }>) :
      <{ Γ / δ ⊢ if0 t₁ then t₂ else t₃ ⦂ τ }>
  -- unit
  | unit {Γ : Context} :
      <{ Γ / δ ⊢ unit ⦂ Unit }>
  -- references
  | loc_ {Γ : Context} {l : Nat}
      (h : l < δ.length) :
      <{ Γ / δ ⊢ ~(Tm.loc l) ⦂ Ref ~(δ[l]) }>
  | ref_ {Γ : Context} {t₁ : Tm} {τ₁ : Ty}
      (h : <{ Γ / δ ⊢ t₁ ⦂ τ₁ }>) :
      <{ Γ / δ ⊢ ref t₁ ⦂ Ref τ₁ }>
  | deref {Γ : Context} {t₁ : Tm} {τ₁ : Ty}
      (h : <{ Γ / δ ⊢ t₁ ⦂ Ref τ₁ }>) :
      <{ Γ / δ ⊢ !t₁ ⦂ τ₁ }>
  | assign {Γ : Context} {t₁ t₂ : Tm} {τ₂ : Ty}
      (h₁ : <{ Γ / δ ⊢ t₁ ⦂ Ref τ₂ }>)
      (h₂ : <{ Γ / δ ⊢ t₂ ⦂ τ₂ }>) :
      <{ Γ / δ ⊢ t₁ := t₂ ⦂ Unit }>

attribute [StlcRefTyping] HasType.var HasType.abs HasType.app
    HasType.const HasType.succ HasType.pred HasType.mult
    HasType.ite0 HasType.unit
    HasType.loc_ HasType.ref_ HasType.deref HasType.assign

--  THE FOLLOWING DETAILS CAN BE SKIPPED (Notation encoding)
open Lean PrettyPrinter StlcCommon.Delab in
@[app_unexpander HasType]
def HasType.unexpand : Unexpander
  | `($_ $δ $Γ $t $T) => do
      let Γ' ← unexpandCtx Γ
      `(<{ $Γ':stlcCtx / $δ ⊢ $(getTm t):stlcTm ⦂ $(getTy T):stlcTy }>)
  | _ => throw ()
--  END DETAILS

--  Of course, these typing rules will accurately predict the results of
--  reduction only if the concrete store used during reduction actually
--  conforms to the store typing that we assume for purposes of
--  typechecking. This proviso exactly parallels the situation with free
--  variables in the basic STLC: the substitution lemma promises that, if
--  `Γ / δ ⊢ t : T`, then we can replace the free variables in `τ` with
--  values of the types listed in `Γ` to obtain a closed term of type `τ`,
--  which, by the type preservation theorem will reduce to a final result
--  of type `τ` if it yields any result at all. We will see below how to
--  formalize an analogous intuition for stores and store typings.
--
--  However, for purposes of typechecking the terms that programmers
--  actually write, we do not need to do anything tricky to guess what
--  store typing we should use. Concrete locations arise only in terms that
--  are the intermediate results of reduction; they are not in the language
--  that programmers write. Thus, we can simply typecheck the programmer's
--  terms with respect to the *empty* store typing. As reduction proceeds
--  and new locations are created, we will always be able to see how to
--  extend the store typing by looking at the type of the initial values
--  being placed in newly allocated cells; this intuition is formalized in
--  the statement of the type preservation theorem below.

--  ## Properties

--  Our final task is to check that standard type safety properties
--  continue to hold for the STLC with references. The progress theorem
--  ("well-typed terms are not stuck") can be stated and proved almost as
--  for the STLC; we just need to add a few straightforward cases to the
--  proof to deal with the new constructs, so let's get it out of the way
--  first. The preservation theorem is a bit more interesting, and takes
--  some more work to state correctly.

--  ### Well-Typed Stores

--  Since we have extended both the reduction relation (with initial and
--  final stores) and the typing relation (with a store typing), we need
--  some way of relating the two. Consider trying to state progress using
--  only the two relations as they stand, with no connection between `ρ`
--  and `δ`: this is wrong:

sf_expect_failure_in
  theorem progress_wrong (δ : StoreTy) (t : Tm) (τ : Ty) (ρ : Store)
      (hTy : <{ ∅ / δ ⊢ t ⦂ τ }>) :
      (t.IsValue ∨ ∃ t' ρ', t / ρ ⟶ t' / ρ') := by

--  The trouble is that `hTy` says nothing about the actual store `ρ` we're
--  reducing against. For example, take `δ[0] = Nat`, so that `!(loc 0)` is
--  well typed at type `Nat`; but take `ρ` to be the empty store, so that
--  `ρ[0]` is undefined. Then `!(loc 0)` is stuck: it isn't a value, and it
--  can't take a step either, since there's no location `0` in `ρ` to look
--  up. We need to rule this out by requiring that `ρ` actually satisfies
--  the assumptions `δ` makes about it. We say that a store `ρ` is *well
--  typed* with respect to a store typing `δ` if the term at each location
--  `l` in `ρ` has the type at location `l` in `δ`. Since only closed terms
--  ever get stored in locations (why?), it suffices to type them in the
--  empty context. The following definition of `StoreWellTyped` formalizes
--  this:

def StoreWellTyped (δ:StoreTy) (ρ:Store) :=
  δ.length = ρ.length ∧
  (∀ (l : Nat), l < ρ.length → <{ ∅ / δ ⊢ ~(ρ[l]) ⦂ ~(δ[l]) }>)

--  Informally, we will write `δ ⊢ ρ` for `StoreWellTyped δ ρ`.

scoped notation:40 δ:41 " ⊢ " ρ:41 => StoreWellTyped δ ρ

--  Intuitively, a store `ρ` is consistent with a store typing `δ` if every
--  value in the store has the type predicted by the store typing. The only
--  subtle point is the fact that, when typing the values in the store, we
--  supply the very same store typing to the typing relation. This allows
--  us to type circular stores like the one we saw above.

--  ### Exercise (3 stars): store_not_unique ⭐⭐⭐

--  Can you find a store `ρ`, and two different store typings `δ₁` and `δ₂`
--  such that both `δ₁ ⊢ ρ` and `δ₂ ⊢ ρ`?

--  Let `ρ` be a store with a single location `0`, such that `ρ` =
--  `λX:Unit. (!(loc 0))(X)`. Then `ρ` is well typed with respect to both
--  of the following store typings: δ₁ = `Unit → Unit` δ₂ =
--  `Unit → (Unit→Unit)`. In fact, it is well typed with respect to any
--  store typing of the form δ = `Unit → τ` for any type `τ`.

theorem store_not_unique:
  exists ρ, exists δ₁, exists δ₂,
    δ₁ ⊢ ρ ∧ δ₂ ⊢ ρ ∧ δ₁ ≠ δ₂ := by
  exists (<{ λX:Unit. (!(loc 0)) X }> :: []);
  exists (<{ Unit → Unit }> :: []);
  exists (<{ Unit → Nat }> :: []);
  constructor
  · simp [StoreWellTyped]
    apply_rules using StlcRefTyping
    simp
  · constructor
    · simp [StoreWellTyped]
      apply_rules using StlcRefTyping
      simp
    · simp

--  ### Progress

--  The Progress proof is very similar to the one for the STLC, with a few
--  new cases for the new syntactic constructs. The `deref` and `assign`
--  cases are where `hStoreTy` comes in.

theorem progress (δ : StoreTy) (t : Tm) (τ : Ty) (ρ : Store)
  (hTy : <{ ∅ / δ ⊢ t ⦂ τ }>)
  (hStoreTy : δ ⊢ ρ) :
  (t.IsValue ∨ ∃ t' ρ', t / ρ ⟶ t' / ρ') := by
    have ⟨hLen, _⟩ := hStoreTy
    generalize heq : (∅ : Context) = Γ at hTy
    induction hTy with (subst_vars; first
      | contradiction
      -- discharge cases where `t` is obviously a value
      | try (left; constructor; done))
    | app h₁ _ ih₁ ih₂ =>
      right; cases ih₁ (by rfl) with
      -- t₁ is a value
      | inl hv₁ =>
        cases ih₂ (by rfl) with
        -- t₂ is a value
        | inl hv₂ =>
          cases hv₁ <;> try contradiction
          apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
        -- t₂ steps
        | inr hs₂ =>
          have ⟨t₂', ρ', hs₂⟩ := hs₂
          apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
      -- t₁ steps
      | inr hs₁ =>
        have ⟨t₁', ρ', hs₁⟩ := hs₁
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | succ h ih
    | pred h ih =>
      -- these two cases are the same
      right; cases ih (by rfl) with
      -- t₁ is a value
      | inl hv =>
        cases hv <;> try contradiction
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
      -- t₁ steps
      | inr hs =>
        have ⟨t₁', ρ', hs⟩ := hs
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | mult h₁ h₂ ih₁ ih₂ =>
      right; cases ih₁ (by rfl) with
      -- t₁ is a value
      | inl hv₁ =>
        cases ih₂ (by rfl) with
        -- t₂ is a value
        | inl hv₂ =>
          cases hv₁ <;> try contradiction
          cases hv₂ <;> try contradiction
          apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
        -- t₂ steps
        | inr hs₂ =>
          have ⟨t₂', ρ', hs₂⟩ := hs₂
          apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
      -- t₁ steps
      | inr hs₁ =>
        have ⟨t₁', ρ', hs₁⟩ := hs₁
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | ite0 h₁ _ _ ih₁ _ _ =>
      right; cases ih₁ (by rfl) with
      -- t₁ is a value
      | inl hv₁ =>
        cases hv₁ with (try contradiction)
        | nat n =>
          cases n <;> (apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval)
      -- t₁ steps
      | inr hs₁ =>
        have ⟨t₁', ρ', hs₁⟩ := hs₁
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | ref_ _ ih =>
      right; cases ih (by rfl) with
      -- t₁ is a value
      | inl hv =>
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
      -- t₁ steps
      | inr hs =>
        have ⟨t₁', ρ', hs⟩ := hs
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | deref h ih =>
      right; cases ih (by rfl) with
      -- t₁ is a value; its typing tells us `l < δ.length`, and
      -- `hLen` turns this into `l < ρ.length`, so `ρ[l]` is
      -- actually defined and we can step to it
      | inl hv =>
        cases hv with (inversion h)
        | loc_ l => exists ρ[l], ρ; apply Step.derefLoc; lia
      -- t₁ steps
      | inr hs =>
        have ⟨t₁', ρ', hs⟩ := hs
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | @assign _ _ t₂ _ h₁ _ ih₁ ih₂ =>
      right; cases ih₁ (by rfl) with
      -- t₁ is a value
      | inl hv₁ =>
        cases ih₂ (by rfl) with
        -- t₂ is a value
        | inl hv₂ =>
          -- as in `deref`, `hLen` turns `l < δ.length` into
          -- `l < ρ.length`, so `ρ.set l t₂` is well defined
          cases hv₁ with (inversion h₁)
          | loc_ l => exists <{ unit }>, ρ.set l t₂; apply Step.assign hv₂; lia
        -- t₂ steps
        | inr hs₂ =>
          have ⟨_, _, _⟩ := hs₂
          apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
      -- t₁ steps
      | inr hs₁ =>
        have ⟨t₁', ρ', hs₁⟩ := hs₁
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval

--  This proof is pretty long, and many of the cases are repetitive. With
--  judicious use of automation, we can make it much shorter:

theorem progress_shorter (δ : StoreTy) (t : Tm) (τ : Ty) (ρ : Store)
  (hTy : <{ ∅ / δ ⊢ t ⦂ τ }>)
  (hStoreTy : δ ⊢ ρ) :
  (t.IsValue ∨ ∃ t' ρ', t / ρ ⟶ t' / ρ') := by
    have ⟨hLen, _⟩ := hStoreTy
    generalize heq : (∅ : Context) = Γ at hTy
    induction hTy with (
      subst_vars; first
      | contradiction
      -- discharge cases where `t` is obviously a value
      | (left; constructor; done)
      -- otherwise, `t` steps
      | (right
         -- we want to apply our inductive hypothesis, but we can't
         -- name it in our automation. Instead we restate the result
         -- we want and use `solve_by_elim` to figure out how to
         -- prove it using the unnamed `ih`
         (obtain hv | ⟨t', ρ', hs⟩ : Tm.IsValue _ ∨ ∃ t' ρ', _ / ρ ⟶ t' / ρ' := by
           solve_by_elim) <;>
         -- handle simple cases where `t`'s type gives us
         -- one possible value
         try
           (try (cases hv <;> try contradiction)) <;>
           (apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval)))
    | app h₁ _ _ ih₂ =>
      cases hv <;> inversion h₁
      obtain hv₂ | ⟨t₂', ρ', hs₂⟩ := ih₂ (by rfl) <;>
      (apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval)
    | mult h₁ h₂ _ ih₂ =>
      cases hv <;> try contradiction
      cases ih₂ (by rfl) with
      | inl hv₂ =>
        cases hv₂ <;> try contradiction
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
      | inr hs₂ =>
        have ⟨t₂', ρ', hs₂⟩ := hs₂
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval
    | ite0 h₁ =>
      cases hv with (inversion h₁)
      | nat n =>
        cases n <;>
        (apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval)
    | deref h =>
      cases hv <;> inversion h
      apply Exists.intro; apply Exists.intro; apply Step.derefLoc; lia
    | assign h₁ _ _ ih₂ =>
      cases hv <;> inversion h₁
      cases ih₂ (by rfl) with
      | inl hv₂ =>
        apply Exists.intro; apply Exists.intro; apply Step.assign hv₂; lia
      | inr hs₂ =>
        have ⟨t₂', ρ', hs₂⟩ := hs₂
        apply Exists.intro; apply Exists.intro; solve_by_elim using StlcRefEval

--  ### Extending Store Typings

--  Having proved progress, let's turn our attention to preservation. Here
--  is a first attempt at stating it, using the `StoreWellTyped` relation
--  we just defined:

sf_expect_failure_in
  theorem preservation_wrong (δ : StoreTy) (τ : Ty) (t t' : Tm) (ρ ρ' : Store) :
    <{ ∅ / δ ⊢ t ⦂ τ }> →
    t / ρ ⟶ t' / ρ' →
    δ ⊢ ρ →
    <{ ∅ / δ ⊢ t' ⦂ τ }> := by

--  This statement is fine for all of the reduction rules except the
--  allocation rule `refValue`. The problem is that this rule yields a
--  store with a larger domain than the initial store, which falsifies the
--  conclusion of the above statement: if `ρ'` includes a binding for a
--  fresh location `l`, then `l` cannot be in the domain of `δ`, and it
--  will not be the case that `t'` (which definitely mentions `l`) is
--  typable under `δ`.
--
--  Evidently, since the store can increase in size during reduction, we
--  need to allow the store *typing* to grow during reduction as well. This
--  motivates the following definition. We say that the store type `δ'`
--  *extends* `δ` if `δ'` is just `δ` with some new types added to the end.

inductive Extends : StoreTy → StoreTy → Prop where
  | nil (δ' : StoreTy) : Extends δ' []
  | cons (τ : Ty) {δ' δ : StoreTy} (h : Extends δ' δ) :
      Extends (τ::δ') (τ::δ)

attribute [StlcRefTyping] Extends.nil Extends.cons

--  For example, the store typing `[Nat]` with a single location of type
--  `Nat` extends the empty store typing.
--
--  We'll need a few technical lemmas about extended contexts. First,
--  looking up a type in an extended store typing yields the same result as
--  in the original:

theorem extends_lookup {l : Nat} {δ δ' : StoreTy}
  (h₁ : l < δ.length)
  (h₂ : Extends δ' δ) :
  δ'[l] = δ[l] := by

    induction δ generalizing l δ' with
    | nil => simp_all
    | cons hd tl ih =>
      cases δ' with
      | nil => inversion h₂
      | cons hd' tl' =>
        inversion h₂
        cases l with
        | zero => rfl
        | succ l =>
          simp only [StoreTy_get_succ_tl]; apply ih
          · simp_all
          · assumption

--  Next, if `δ'` extends `δ`, the length of `δ'` is at least that of `δ`.

theorem length_extends {l : Nat} {δ δ' : StoreTy}
  (h₁ : l < δ.length)
  (h₂ : Extends δ' δ) :
  l < δ'.length := by
    induction h₂ generalizing l with
    | nil => simp_all
    | cons τ h ih =>
        simp only [List.length_cons]
        cases l with
        | zero => lia
        | succ l' =>
          apply Nat.succ_lt_succ; apply ih
          simp_all

--  Finally, `δ ++ δ'` extends `δ`, and `Extends` is reflexive.

theorem extends_app (δ δ' : StoreTy) : Extends (δ ++ δ') δ := by
  induction δ generalizing δ' <;> apply_rules using StlcRefTyping

theorem extends_refl (δ : StoreTy) : Extends δ δ := by
  induction δ <;> apply_rules using StlcRefTyping

--  ### Preservation

--  We can now give the correct statement of the type preservation
--  property:

def preservation_theorem {δ : StoreTy} {t t' : Tm} {τ : Ty} {ρ ρ' : Store} :=
  (hTy : <{ ∅ / δ ⊢ t ⦂ τ }>) →
  (hStoreTy : δ ⊢ ρ) →
  (hEval : t / ρ ⟶ t' / ρ') →
    ∃ δ', Extends δ' δ ∧ (<{ ∅ / δ' ⊢ t' ⦂ τ }>) ∧ (δ' ⊢ ρ')

--  Note that the preservation theorem merely asserts that there is *some*
--  store typing `δ'` extending `δ` (i.e., agreeing with `δ` on the values
--  of all the old locations) such that the new term `t'` is well typed
--  with respect to `δ'`; it does not tell us exactly what `δ'` is. It is
--  intuitively clear, of course, that `δ'` is either `δ` or else exactly
--  `δ ++ [τ₁]`, where `τ₁` is the type of the value `v₁` in the extended
--  store `ρ ++ [v₁]`, but stating this explicitly would complicate the
--  statement of the theorem without making it any more useful: the weaker
--  version above is already in the right form (because its conclusion
--  implies its hypothesis) to "turn the crank" repeatedly and conclude
--  that every *sequence* of reduction steps preserves well-typedness.
--  Combining this with the progress property, we obtain the usual
--  guarantee that "well-typed programs never go wrong."
--
--  In order to prove this, we'll need a few lemmas, as usual.

--  #### Substitution Lemma

--  First, we need an easy extension of the standard substitution lemma,
--  along with the same machinery about context invariance that we used in
--  the proof of the substitution lemma for the STLC.

theorem weakening {Γ Γ' : Context} {δ : StoreTy} {t : Tm} {τ: Ty}
    (hi : Γ ⊆ Γ')
    (ht : <{ Γ / δ ⊢ t ⦂ τ }>) :
     <{ Γ' / δ ⊢ t ⦂ τ }> := by
  induction ht generalizing Γ' with (apply_rules [PartialMap.update_subset] using StlcRefTyping)

theorem weakening_empty {Γ : Context} {δ : StoreTy} {t : Tm} {τ: Ty}
    (ht :<{ ∅ / δ ⊢ t ⦂ τ }>) :
    <{ Γ / δ ⊢ t ⦂ τ }> := by
  apply weakening (Γ := ∅)
  · intros x b contra
    contradiction
  · assumption

theorem substitution_preserves_typing (Γ : Context) (δ : StoreTy) (x : String)
    (τ₁ : Ty) (t v : Tm) (τ : Ty)
    (ht : <{ x ↦ τ₁ ; Γ / δ⊢ t ⦂ τ }>)
    (hv : <{ ∅ / δ ⊢ v ⦂ τ₁ }>) :
    <{ Γ / δ ⊢ [x := v] t ⦂ τ }> := by
  induction t generalizing Γ τ with (
    rw [subst]; try (inversion ht; apply_rules using StlcRefTyping; done))
    | var y =>
        inversion ht with | _ h =>
        by_cases h₁ : x = y
        · subst h₁; simp at h; subst h;
          apply weakening_empty at hv
          simp; assumption
        · rw [PartialMap.update_neq] at h <;> simp_all
          apply_rules using StlcRefTyping
    | abs y _ _ ih =>
        inversion ht with | _ h =>
        by_cases h₁ : x = y
        · simp_all [PartialMap.update_shadow]; apply_rules using StlcRefTyping
        · rw [PartialMap.update_permute] at h
          · simp_all; apply_rules using StlcRefTyping
          · lia

--  #### Assignment Preserves Store Typing

--  Next, we must show that replacing the contents of a cell in the store
--  with a new value of appropriate type does not change the overall type
--  of the store. (This is needed for the `assign` rule.)

theorem assign_pres_store_typing {δ : StoreTy} {ρ : Store} {l : Nat} {t : Tm}
  (hLen : l < ρ.length)
  (hStoreTy : δ ⊢ ρ)
  (hTy : <{ ∅ / δ ⊢ t ⦂ ~(δ[l]) }>) :
  δ ⊢ ρ.set l t := by
    have ⟨h₁, h₂⟩ := hStoreTy
    constructor
    · simp_all [List.length_set]
    · intro l' hLen'
      by_cases h₁ : l' = l
      · subst_vars
        rw [Store_get_set_eq] <;> assumption
      · rw [Store_get_set_neq] <;> try assumption
        apply h₂
        simp_all [List.length_set]

--  #### Weakening for Stores

--  Finally, we need a lemma on store typings, stating that, if a store
--  typing is extended with a new location, the extended one still allows
--  us to assign the same types to the same terms as the original.

theorem store_weakening {Γ : Context} {δ δ' : StoreTy} {t : Tm} {τ : Ty}
  (hExt : Extends δ' δ)
  (hTy : <{ Γ / δ ⊢ t ⦂ τ }>) :
  <{ Γ / δ' ⊢ t ⦂ τ }> := by
    induction hTy with (try (apply_rules using StlcRefTyping; done))
    | loc_ h =>
        rw [←extends_lookup] <;> try assumption
        apply HasType.loc_
        apply length_extends <;> assumption

--  We can use the `store_weakening` lemma to prove that if a store is well
--  typed with respect to a store typing, then the store extended with a
--  new term `t₁` will still be well typed with respect to the store typing
--  extended with `t₁`'s type, `τ₁`.

theorem store_well_typed_app {δ : StoreTy} {ρ : Store} {t₁ : Tm} {τ₁ : Ty}
  (hStoreTy : δ ⊢ ρ)
  (hTy : <{ ∅ / δ ⊢ t₁ ⦂ τ₁ }>) :
  (δ.concat τ₁) ⊢ (ρ.concat t₁) := by
    have ⟨h₁, h₂⟩ := hStoreTy
    simp_all only [List.concat_eq_append]
    constructor
    · simp_all
    · simp_all only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      intro l hl
      inversion hl with
      | refl =>
          apply store_weakening <;> try assumption
          apply extends_app
          simp_all [MyGetElem.getElem]
      | step hl =>
          apply store_weakening <;> try assumption
          · apply extends_app
          · have hl' : l < ρ.length := by lia
            simp_all [MyGetElem.getElem, List.getElem?_append_left]

--  #### The Proof!

--  Now that we've got everything set up right, the proof of preservation
--  is actually quite straightforward. Where progress's `deref` and
--  `assign` cases only needed a location to *exist* in the store, these
--  cases of preservation need to know that its *contents* actually have
--  the type `δ` claims for it.

theorem preservation {δ : StoreTy} {t t' : Tm} {τ : Ty} {ρ ρ' : Store}
  (hTy : <{ ∅ / δ ⊢ t ⦂ τ }>)
  (hStoreTy : δ ⊢ ρ)
  (hEval : t / ρ ⟶ t' / ρ') :
    ∃ δ', Extends δ' δ ∧ (<{ ∅ / δ' ⊢ t' ⦂ τ }>) ∧ (δ' ⊢ ρ') := by

    generalize heq : (∅ : Context) = Γ at hTy
    -- discharge the goals where `t` doesn't step
    induction hTy generalizing t' with (
      subst_vars; try (inversion hEval; done))
    | app h₁ h₂ ih₁ ih₂ =>
      inversion hEval with
      | appAbs =>
        inversion h₁ with | abs h =>
        exists δ; constructor
        apply extends_refl; constructor
        apply_rules [substitution_preserves_typing, extends_refl]
          using StlcRefTyping
        assumption
      | app₁ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₁ hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
      | app₂ _ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₂ hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
    | succ _ ih =>
      inversion hEval with
      | succNat =>
        exists δ; constructor
        apply extends_refl; constructor
        constructor
        assumption
      | succ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
    | pred _ ih =>
      inversion hEval with
      | predConst =>
        exists δ; constructor
        apply extends_refl; constructor
        constructor
        assumption
      | pred hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
    | mult h₁ h₂ ih₁ ih₂ =>
      inversion hEval with
      | multConst =>
        exists δ; constructor
        apply extends_refl; constructor
        constructor
        assumption
      | mult₁ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₁ hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
      | mult₂ _ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₂ hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
    | ite0 _ h₂ h₃ ih₁ _ _ =>
      inversion hEval with
      | if0Step hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₁ hs rfl
        exists δ'; constructor
        assumption; constructor
        constructor <;> solve_by_elim [store_weakening] using StlcRefTyping
        assumption
      | if0Zero =>
        exists δ; constructor
        apply extends_refl; constructor <;> assumption
      | if0Nonzero =>
        exists δ; constructor
        apply extends_refl; constructor <;> assumption
    | @ref_ _ _ τ₁ h ih =>
      inversion hEval with
      | refValue =>
        exists δ.concat τ₁; constructor
        · rw [List.concat_eq_append]; apply extends_app
        · constructor
          · have h : <{Ref τ₁}> = <{Ref ~((δ.concat τ₁)[ρ.length])}> := by
              simp_all [StoreWellTyped, MyGetElem.getElem]
            rw [h]
            constructor
            simp [StoreWellTyped] at hStoreTy ⊢; lia
          · apply store_well_typed_app <;> assumption
      | ref_ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
    | deref h ih =>
      inversion hEval with
      | derefLoc hl =>
        inversion h
        exists δ; constructor
        apply extends_refl; constructor
        -- `h₂` is exactly the fact that `ρ[l]` has the type
        -- `δ` claims for it
        have ⟨h₁, h₂⟩ := hStoreTy
        apply h₂ <;> assumption
        assumption
      | deref hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
    | assign h₁ h₂ ih₁ ih₂ =>
      inversion hEval with
      | assign _ hl =>
        inversion h₁
        exists δ; constructor
        apply extends_refl; constructor
        constructor
        -- `assign_pres_store_typing` needs the new value's type
        -- to match `δ[l]`
        apply assign_pres_store_typing <;> assumption
      | assign₁ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₁ hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption
      | assign₂ _ hs =>
        have ⟨δ', hExt, hTy', hStoreTy'⟩ := ih₂ hs rfl
        exists δ'; constructor
        assumption; constructor
        solve_by_elim [store_weakening] using StlcRefTyping
        assumption

--  This proof is pretty long, and once again, with judicious use of
--  automation, we can make it much shorter:

theorem preservation_shorter {δ : StoreTy} {t t' : Tm} {τ : Ty}
  {ρ ρ' : Store}
  (hTy : <{ ∅ / δ ⊢ t ⦂ τ }>)
  (hStoreTy : δ ⊢ ρ)
  (hEval : t / ρ ⟶ t' / ρ') :
    ∃ δ', Extends δ' δ ∧ (<{ ∅ / δ' ⊢ t' ⦂ τ }>) ∧ (δ' ⊢ ρ') := by

      generalize heq : (∅ : Context) = Γ at hTy
      induction hTy generalizing t' with (
        subst_vars <;>
        -- discharge the goals where `t` doesn't step
        inversion hEval <;>
        -- handle the congruence cases where the store typing grows,
        -- but in an uninteresting way
        (try
          -- same trick as in the progress proof above, to get
          -- around our unnamed `ih`
          obtain ⟨δ', hExt, hTy', hStoreTy'⟩ :
              ∃ δ', Extends δ' δ ∧ _ ∧ (δ' ⊢ ρ') := by
            solve_by_elim
          exists δ'; constructor
          assumption; constructor
          constructor <;>
            solve_by_elim [store_weakening] using StlcRefTyping
          assumption) <;>
        -- handle the cases where the store doesn't grow
        (try
          exists δ; constructor
          apply extends_refl; constructor
          solve_by_elim using StlcRefTyping
          assumption))
    | app h₁ h₂ ih₁ ih₂ =>
      inversion h₁
      exists δ; constructor
      apply extends_refl; constructor
      apply_rules [substitution_preserves_typing] using StlcRefTyping
      assumption
    | @ref_ _ _ τ₁ =>
      exists δ.concat τ₁; constructor
      · rw [List.concat_eq_append]; apply extends_app
      · constructor
        · have h : <{Ref τ₁}> = <{Ref ~((δ.concat τ₁)[ρ.length])}> := by
            simp_all [StoreWellTyped, MyGetElem.getElem]
          rw [h]
          constructor
          simp [StoreWellTyped] at hStoreTy ⊢; lia
        · apply store_well_typed_app <;> assumption
    | deref h =>
      inversion h
      exists δ; constructor
      apply extends_refl; constructor
      have ⟨_, h₂⟩ := hStoreTy; apply h₂; assumption
      assumption
    | assign h₁ =>
      inversion h₁
      exists δ; constructor
      apply extends_refl; constructor
      constructor
      apply assign_pres_store_typing <;> assumption

--  This shorter proof only handles the interesting cases (`app`, `deref`,
--  `assign`, and `ref`) manually, and solves all the mechanical ones
--  automatically.

--  ### Exercise (3 stars): preservation_informal (Manually graded) ⭐⭐⭐

--  Write a careful informal proof of the preservation theorem,
--  concentrating on the `app`, `deref`, `assign`, and `ref` cases.

--  *Proof*: By induction on a derivation of `∅ / [] ⊢ t : τ`.
--  - If the last rule in the derivation is `app`, then `t = t₁ t₂` for
--    some `t₁` and `t₂` and `τ = τ₁₂`, with `∅ / δ ⊢ t₁ : τ₁₁ → τ₁₂` and
--    `∅ / δ ⊢ t₂ : τ₁₁`. There are three cases to consider, one for each
--    rule that could have been used to show that `t₁ t₂` takes a step to
--    `t'`.
--    - Suppose `t₁ t₂` takes a step by `app₁`, with `t₁` stepping to `t₁'`
--      and new store `ρ'`. Then by the IH there is some store typing `δ'`
--      such that `δ'` extends `δ`, `ρ'` is well typed with respect to
--      `δ'`, and `∅ / δ' ⊢ t₁' : τ₁₁ → τ₁₂`. We also know
--      `∅ / δ' ⊢ t₂ : τ₁₁` by the `store_weakening` lemma. Hence,
--      `∅ / δ' ⊢ t₁' t₂` by `app`.
--    - The `app₂` case is similar.
--    - Suppose `t₁ t₂` takes a step by `appAbs`. Then `t₁ = λx:τ₁₁. t₁₂`
--      and `t₁ t₂` steps to `[x:=t₂] t₁₂`; the desired result now follows
--      from the substitution lemma, taking `δ' = δ`.
--
--  - If the last rule in the derivation is `ref`, then `t = ref t₁` for
--    some `t₁` and `∅ / δ ⊢ t₁ : τ₁` for some `τ₁`, with `τ = Ref τ₁`.
--    There are two cases to consider, one for each rule that could have
--    been used to show that `ref t₁` takes a step to `t'`.
--    - Suppose `ref t₁` takes a step by `ref`, with `t₁` stepping to `t₁'`
--      and new store `ρ'`. Then by the IH there is some store typing `δ'`
--      such that `δ'` extends `δ`, `ρ'` is well typed with respect to
--      `δ'`, and `∅ / δ' ⊢ t₁' : τ₁`. Hence, `∅ / δ' ⊢ ref t₁' : Ref τ₁`
--      by `ref`.
--    - Suppose `ref t₁` takes a step by `refValue`. Then `t₁` is a value,
--      `ρ' = ρ.concat t₁`, and `t'` is the length of `ρ` - i.e., the
--      location of `t₁` in `ρ'`. If we choose `δ' = δ.concat τ₁`, we
--      obtain
--      - `δ'` extends `δ` by construction
--      - `ρ'` is well typed with respect to `δ'` because `ρ` is well typed
--        with respect to `δ` and the last element, `t₁`, has type `τ₁`
--        under `δ`, hence also under `δ'` by the store weakening lemma
--      - `∅ / δ' ⊢ l : Ref τ₁` by `loc` as required.
--
--  - If the last rule in the derivation is `deref`, then `t = !t₁` for
--    some `t₁` and `∅ / δ ⊢ t₁ : Ref τ`. There are two cases to consider,
--    one for each rule that could have been used to show that `!t₁` takes
--    a step to `t'`.
--    - Suppose `!t₁` takes a step by `deref`, with `t₁` stepping to `t₁'`
--      and new store `ρ'`. Then by the IH there is some store typing `δ'`
--      such that `δ'` extends `δ`, `ρ'` is well typed with respect to
--      `δ'`, and `∅ / δ' ⊢ t₁' : Ref τ`. Hence, `∅ / δ' ⊢ !t₁' : τ` by
--      `deref`.
--    - Suppose `ref t₁` takes a step by `derefLoc`. Then `t₁` is some
--      location `l` and `t'` is the contents of `ρ` at location `l`.
--      Moreover, the typing rule used to derive `∅ / δ ⊢ l : Ref τ` must
--      be `loc`, so the contents of `δ` at location `l` is `τ`. Now, since
--      `ρ` is well typed with respect to `δ`, we know that
--      `∅ / δ ⊢ t' : τ`, as required.
--
--  - If the last rule in the derivation is `assign`, then `t = t₁ := t₂`
--    for some `t₁` and `t₂`, with `∅ / δ ⊢ t₁ : Ref τ₂` and
--    `∅ / δ ⊢ t₂ : τ₂` for some `τ₂`; moreover, `τ = Unit`. There are now
--    three cases to consider, one for each rule that could have been used
--    to show that `t₁ := t₂` takes a step to `t'`.
--    - The cases where `t₁ := t₂` takes a step by either `assign₁` or
--      `assign₂` are similar to the congruence rule cases above.
--
--    - Suppose `t₁ := t₂` takes a step by `assign`. Then `t₁` is some
--      location `l`, `t₂` is some value, `t'` is `unit`, and `ρ'` is
--      formed from `ρ` by updating the contents of location `l` with `t₂`.
--
--      Moreover, the typing rule used to derive `∅ / δ ⊢ l : Ref τ₂` must
--      be `loc`, so the contents of `δ` at location `l` is `τ₂`. Now,
--      `∅ / δ ⊢ unit : Unit` by `unit`. Moreover, since `ρ` is well typed
--      with respect to `δ` and we know `∅ / δ ⊢ t₂ : τ₂`, we know that
--      `ρ'` is well typed with respect to `δ` by lemma
--      `assign_pres_store_typing`. So we can take `δ' = δ` and finish this
--      case.
--
--    - (Other cases elided...)
--
--  *QED*.

--  ## References and Nontermination

--  An important fact about the STLC is that it is *normalizing* — that is,
--  every well-typed term can be reduced to a value in a finite number of
--  steps.
--
--  What about STLC + references? Surprisingly, adding references causes us
--  to lose the normalization property: there exist well-typed terms in the
--  STLC + references which can continue to reduce forever, without ever
--  reaching a normal form!
--
--  How can we construct such a term? The main idea is to make a function
--  which calls itself. We first make a function which calls another
--  function stored in a reference cell; the trick is that we then smuggle
--  in a reference to itself!
--
--      (λR : Ref (Unit → Unit).
--          R := (λX:Unit. (!R) unit); (!R) unit)
--      (ref (λX:Unit. unit))
--
--  First, `ref (λX:Unit.unit)` creates a reference to a cell of type
--  `Unit → Unit`. We then pass this reference as the argument to a
--  function which binds it to the name `R`, and assigns to it the function
--  `λX:Unit.(!R) unit` — that is, the function which ignores its argument
--  and calls the function stored in `R` on the argument `unit`; but of
--  course, that function is itself! To start the divergent loop, we
--  execute the function stored in the cell by evaluating `(!r) unit`.
--
--  Here is the divergent term in Lean:

namespace RefsAndNontermination

def loop_fun := <{ λX : Unit. (!R) unit }>

def loop :=
  <{ (λR : Ref (Unit → Unit). (( R := (λX : Unit. (!R) unit) );  ( (! R) unit ) ))
     (ref (λX : Unit. unit)) }>

--  This term is well typed:

theorem loop_typeable : ∃ τ, <{ ∅ / [] ⊢ loop ⦂ τ }> := by
  apply Exists.intro
  apply_rules using StlcRefTyping

--  To show formally that the term diverges, we first define the
--  `step_closure` of the single-step reduction relation, written `⟶+`.
--  This is just like the reflexive step closure of single-step reduction
--  (which we're been writing `⟶*`), except that it is not reflexive:
--  `t ⟶+ t'` means that `τ` can reach `t'` by *one or more* steps of
--  reduction.

inductive StepClosure {X:Type} (R: Relation X) : X → X → Prop :=
  | one {x y : X} (h₁ : R x y) : StepClosure R x y
  | step {x y z : X} (h₁ : R x y) (h₂ : StepClosure R y z) : StepClosure R x z

scoped notation:40
  t:71 " / " ρ:41 " ⟶+ " t':71 " / " ρ':41 =>
  StepClosure Step (t, ρ) (t', ρ')

--  Now, we can show that the expression `loop` reduces to the expression
--  `!(loc 0) unit` and the size-one store `[R:=(loc 0)] loop_fun`.
--
--  As a convenience, we introduce a slight variant of the `normalize`
--  tactic, called `reduce`, which tries solving the goal with `Multi.refl`
--  at each step, instead of waiting until the goal can't be reduced any
--  more. Of course, the whole point is that `loop` doesn't normalize, so
--  the old `normalize` tactic would just go into an infinite loop reducing
--  it forever!

syntax "reduce" " using " ident,+ : tactic

macro_rules
  | `(tactic| reduce using $xs,*) =>
    `(tactic|
      repeat
        (apply Multi.step
         · solve_by_elim (maxDepth := 15) (constructor := false) [Nat.le.refl, Nat.le.step] using $xs,*
         try apply Multi.refl))

--  Next, we use `reduce` to show that `loop` steps to `!(loc 0) unit`,
--  starting from the ∅ store.

theorem loop_steps_to_loop_fun :
  loop / [] ⟶*  <{ (! (loc 0)) unit }> / [<{ [R := loc 0] loop_fun }>] := by
    reduce using StlcRefEval

--  Finally, we show that the latter expression reduces in two steps to
--  itself!

theorem loop_fun_step_self :
  <{ (! (loc 0)) unit }> / [<{ [R := loc 0] loop_fun }>] ⟶+
  <{ (! (loc 0)) unit }> / [<{ [R := loc 0] loop_fun }>] := by
    apply StepClosure.step; solve_by_elim using StlcRefEval
    apply StepClosure.one; solve_by_elim using StlcRefEval

--  ### Exercise (4 stars): factorial_ref ⭐⭐⭐⭐

--  Use the above ideas to implement a factorial function in STLC with
--  references. (There is no need to prove formally that it really behaves
--  like the factorial. Just finish the example below to make sure it gives
--  the correct result when applied to the argument `4`.)

def factorial : Tm :=
  (
    <{(λR : (Ref (Nat → Nat) ).
            (R := (λX : Nat. if0 X then 1 else (X * ( (!R) (pred X) ) ))); !R  )
      (ref (λX : Nat. X)) }>)

theorem factorial_type : <{ ∅ / [] ⊢ factorial ⦂ (Nat → Nat) }> := by
  apply_rules using StlcRefTyping

--  If your definition is correct, you should be able to finish the example
--  below; the proof should be fully automatic using the `reduce` tactic,
--  once the witness is supplied.

theorem factorial_4 : ∃ (ρ : Store), <{ factorial 4 }> / [] ⟶* .const 24 / ρ := by
  exists [<{ λX : Nat. if0 X then 1 else (X * ((!(loc 0)) (pred X))) }>]
  reduce using StlcRefEval

--  (End of exercise)

end RefsAndNontermination

--  ## References and Subtyping

--  How do references fit in a type system with Subtyping, as is commonly
--  used in object-oriented languages?

--  ### Recalling Subtyping

--  Recall the grammar of types `τ`, so far built from `Nat`, `Unit`, arrow
--  types, and reference types. We extend it with one more base type, `⊤`,
--  the maximum element of the subtype relation:

--  τ ::= ...    (other forms unchanged)
--      | ⊤

--  Recall (from Subtyping) the subsumption rule, which lets a term be used
--  at a supertype of its derived type:
--
--      Γ ⊢ t₁ ⦂ τ₁
--       τ₁ <: τ₂
--      -----------  (sub)
--      Γ ⊢ t₁ ⦂ τ₂
--
--  Also recall the subtyping rules for these types `τ`: reflexivity and
--  transitivity, the rule for `⊤`, and the rule for arrow types, which is
--  contravariant in the argument type and covariant in the result type.
--
--            σ <: υ
--            υ <: τ
--            ------        (trans)
--            σ <: τ
--
--            ------        (refl)
--            τ <: τ
--
--            ------        (⊤)
--            σ <: ⊤
--
--           τ₁ <: σ₁
--           σ₂ <: τ₂
--      ------------------  (arrow)
--      σ₁ → σ₂ <: τ₁ → τ₂

--  ### Subtyping Reference Types

--  What should the subtyping rule for `Ref τ` be? A good guess is to treat
--  `Ref` covariantly.
--
--          τ <: τ'
--      ---------------  (ref_co_wrong)
--      Ref τ <: Ref τ'
--
--  That is, one reference type is a subtype of another if the types of
--  their contents are subtypes. Intuitive as it seems, this rule unsound.
--  To see why, consider the following function, which has type
--  `Ref ⊤ → ⊤ → Unit`.
--
--      λx:Ref ⊤. λy:⊤. x := y
--
--  Now consider a program that uses the function:
--
--      let f:Ref ⊤ → ⊤ → Unit = λx:Ref ⊤. λy:⊤. x := y in
--      let x:Ref (Unit → Unit) = ref (λx:Unit. x) in
--      f x 1
--
--  This program typechecks. The term `ref (λx:Unit. x)` has type
--  `Ref (Unit → Unit)`, and rule `ref_co_wrong` lets us treat that as a
--  subtype of `Ref ⊤`, so the call `f x` is well typed. While the program
--  evaluates safely (producing a unit value), it seems fishy: we
--  initialized the reference with a function, but then assigned to it a
--  number. Could this go wrong? Yes, it can, as we can see by extending
--  the program:
--
--      let f:Ref ⊤ → ⊤ → Unit = λx:Ref ⊤. λy:⊤. x := y in
--      let x:Ref (Unit → Unit) = ref (λx:Unit. x) in
--      f x 1;
--      !x ()
--
--  This program also typechecks: variable `x` has type
--  `Ref (Unit →
--  Unit)`, so `!x` is a function that takes a `Unit`, and
--  thus `!x ()` typechecks, and the whole program has type `Unit`. But the
--  program will get stuck when evaluated, because the value in the
--  location pointed to by `x` is the number `1`, not a function, as a
--  result of the assignment on the line above!
--
--  What happened?
--
--  A good way to think about it is that the rule `(ref_co_wrong)` is only
--  sound in contexts in which the location is *read*. It is safe to
--  dereference a location of type `Ref Nat` in a context expecting a
--  `Ref ⊤`, because dereferencing the storage produces a `Nat`, which (by
--  subtyping) can be used wherever a `⊤` is needed. What happened in our
--  example is that we applied this rule in a context where the location is
--  *written*. The assignment can violate the assumptions made about the
--  type of the same location at other places in the typing derivation: one
--  point in the derivation treats the location's type as
--  `Ref Nat <: Ref ⊤` (the call to `f x 1`), but another treats it as
--  `Ref (Nat → Nat) <: Ref ⊤`. The problem is that `f` acts on its
--  assumption and writes the contents of the location, which then breaks
--  the assumption made at the other program point.
--
--  The solution is to change the subtyping rule for references to be
--  *invariant*:
--
--          τ₁ = τ₂
--      ----------------  (ref)
--      Ref τ₁ <: Ref τ₂

--  ### Read-Only References

--  The invariant rule prevents our problematic program, but prevents some
--  safe programs like `(λx:Ref ⊤. !x) (ref 1)`, because `Ref Nat` is not a
--  subtype of `Ref ⊤`. We can recover some of the lost expressiveness by
--  introducing another type for *read-only* references, which we write
--  `RefRO τ`.
--
--  This may seem like a strange solution: Why would we want a reference we
--  can't write through, when the whole point of references is mutation?
--  The reason is that we get subtyping (covariant) polymorphism for code
--  that only ever reads references, while still allowing references to be
--  written to in other contexts. This is the same idea behind giving a
--  function parameter the type `const T*` in C, or the type `&T` in Rust:
--  the callee's view of the data is restricted to reading, but the caller
--  retains the object's full capabilities (when the call returns).
--
--  Supporting read-only references takes three changes to the system.
--
--  First, change the typing rule for `!t` to require `t` to have type
--  `RefRO τ` instead of `Ref τ`. The other reference typing rules are
--  unchanged.
--
--      Γ ⊢ t₁ ⦂ RefRO τ₁
--      -----------------  (derefRO)
--      Γ ⊢ !t₁ ⦂ τ₁
--
--  Second, add a subtyping rule that says every reference is also a
--  read-only reference.
--
--      ----------------  (refRO_of_ref)
--      Ref τ <: RefRO τ
--
--  Third, add a subtyping rule making `RefRO` covariant, since a read-only
--  reference is only ever read from.
--
--            τ₁ <: τ₂
--      --------------------  (refRO)
--      RefRO τ₁ <: RefRO τ₂
--
--  Now, our safe program typechecks: we read through a `RefRO ⊤` instead
--  of a `Ref ⊤`:
--
--      -- (λx:Ref ⊤. !x) (ref 1) TYPE INCORRECT
--      (λx:RefRO ⊤. !x) (ref 1) -- Ok!
--
--  The argument `ref 1` has type `Ref Nat`; rule `refRO_of_ref` gives
--  `Ref
--  Nat <: RefRO Nat`, and rule `refRO` together with transitivity
--  gives `RefRO Nat <: RefRO ⊤`, so the application typechecks by
--  subsumption. The body `!x` then typechecks by the new `derefRO` rule.
--
--  Here is a more realistic illustration of the idiom described above,
--  reusing the `Person`/`Student` records from Subtyping, where
--  `Student <: Person`:
--
--      let bob: Ref Student = ... in
--      let age: RefRO Person → Nat = λp:RefRO Person. (!p).age in
--      let x:Nat = age bob in
--      bob.gpa := 2
--
--  The application `age bob` typechecks because we can prove that
--  `bob : RefRO Person`, as required by the application, by subsumption:
--  Subtyping rule `refRO_of_ref` gives `Ref Student <: RefRO Student`, and
--  since `Student <: Person`, rule `refRO` gives
--  `RefRO Student <: RefRO Person`; by transitivity,
--  `Ref Student <: RefRO Person`. Crucially, this application does not
--  affect the typing of `bob` after the call; it still has type
--  `Ref Student`, so we can assign to `gpa` from `bob`, which we could not
--  do if it had type `RefRO Person` rather than type `Ref Student`.

--  ### Exercise (2 stars): refro_soundness_informal (Optional, Manually graded) ⭐⭐

--  Give an informal argument for why the extension with `RefRO` is sound.
--  What invariant on the store typing is needed for `Progress`, and must
--  be preserved by `Preservation`?

--  The store-typing invariant does not need to change at all. Recall that
--  a store `ρ` is well typed with respect to a store typing `δ` — written
--  `δ ⊢ ρ` — when every location `l` satisfies `∅ / δ ⊢ ρ[l] ⦂ δ[l]` under
--  the (now subtyping-enriched) typing relation `⊢`. Because `⊢` already
--  includes the rule of subsumption, this already says that `ρ[l]` has
--  **at least** type `δ[l]` — exactly the same definition used before
--  subtyping was added.
--
--  `progress` only needs `δ ⊢ ρ` to guarantee that whenever a derivation
--  bottoms out at `loc l`, `l` is actually a valid index into `ρ`, so that
--  `!(loc l)` and `loc l := v` can always take a step. Adding `RefRO` does
--  not change which terms elaborate to a `loc l` in the first place, so
--  this part of the argument is untouched.
--
--  Preservation is where the real argument is needed, for the new
--  `derefRO` case. Any derivation of `t ⦂ RefRO τ` for a `t` that reduces
--  to `loc l` must, by induction on the derivation, bottom out at
--  `loc l ⦂ Ref δ[l]` — the only rule that directly types a location —
--  followed by `refRO_of_ref` and then some number of `refRO`/`trans`
--  steps. Each `refRO` step only **widens** the type, so the net effect is
--  `δ[l] <: τ`. Since `ρ` is well typed, `ρ[l]` has type `δ[l]`, and
--  `δ[l] <: τ` lets subsumption give `ρ[l]` type `τ` as well — exactly
--  what `derefRO` needs. Because `Ref` itself stays invariant, the
--  `assign` case is untouched: whatever is written at `loc l` still has
--  (exactly) type `δ[l]`, so `δ ⊢ ρ` continues to hold after the step.

--  ### Exercise (3 stars): refwo_design (Optional, Manually graded) ⭐⭐⭐

--  Suppose we added a dual, *write-only* reference type, `RefWO τ`, which
--  permits assignment but not dereference.
--  1. What should be the subtyping rule for `RefWO` itself?
--  2. What should be the subtyping rule relating `Ref` and `RefWO`, and
--     how does the typing rule for assignment need to change?
--  3. Give an example program that typechecks using these new rules but
--     would not typecheck without them.
--  4. Give an informal argument for why these new rules are sound.

--  1. A write-only reference is used only to accept values, so it should
--     be *contravariant*: a reference that accepts at least `τ₁`-typed
--     writes can safely be treated as one that only ever accepts narrower
--     `τ₂`-typed writes, whenever `τ₂ <: τ₁`.
--
--            τ₂ <: τ₁
--      --------------------  (refWO)
--      RefWO τ₁ <: RefWO τ₂
--
--  2. Every reference is also a write-only reference:
--
--      ----------------  (refWO_of_ref)
--      Ref τ <: RefWO τ
--
--  The typing rule for assignment now requires `t₁` to have type
--  `RefWO τ₂` instead of `Ref τ₂` (mirroring how `!t` came to require
--  `RefRO τ`):
--
--      Γ ⊢ t₁ ⦂ RefWO τ₂
--      Γ ⊢ t₂ ⦂ τ₂
--      -------------------  (assignWO)
--      Γ ⊢ t₁ := t₂ ⦂ Unit
--
--  3. Without `RefWO`, the only way to type an assignment is to use a
--     reference's exact `Ref` type. With `RefWO` it is more expressive.
--     For example:
--
--      let f:RefWO Nat → Unit = λx:RefWO Nat. x := 5 in
--      let r:Ref ⊤ = ref (λz:Unit. z) in
--      f r
--
--  Typing `r`'s initial value `λz:Unit. z` at `⊤` (by subsumption, since
--  `Unit → Unit <: ⊤`) before applying the `ref` rule gives `r ⦂ Ref ⊤`.
--  Then `Ref ⊤ <: RefWO ⊤` by `refWO_of_ref`, and `RefWO ⊤ <: RefWO Nat`
--  by `refWO` (since `Nat <: ⊤`), so `r` typechecks as `f`'s argument, and
--  the function writes `5` into the location. This call would not have
--  been allowed before, i.e., in which `f` is typed as `Ref Nat → Unit`,
--  the invariant (ref) rule would *not* allow `Ref ⊤ <: Ref Nat`.
--
--  What stops us from also reading back through `r`, after the assignment
--  by `f`, and hitting the same problem as before? `r` has one static type
--  fixed when it was constructed — individual occurrences may raise that
--  type further by subsumption, but none can recover a narrower type like
--  `Ref (Nat → Nat)`. This means we cannot typecheck the problematic
--  program, slightly adjusted to add the `RefWO` type:
--
--      let f:RefWO Nat → Unit = λx:RefWO Nat. x := 5 in
--      let r:Ref ⊤ = ref (λz:Unit. z) in
--      f r;
--      !r ()
--
--  For `!r ()` to typecheck, `r` would need some type `RefRO (τ' → τ'')`.
--  But the only type reachable from `r`'s fixed `Ref ⊤` is `RefRO ⊤` (via
--  `refRO_of_ref`), and `⊤` is not a subtype of any arrow type, so no
--  `refRO` step can narrow it to one. The capability that let us write
--  through `r` and a function-typed read of `r` are mutually exclusive in
--  the same scope.
--  4. The argument mirrors the one for `RefRO`. Following any derivation
--     of `t ⦂ RefWO τ` for a `t` reducing to `loc l` back to the `loc`
--     rule, through `refWO_of_ref` and any number of `refWO`/`trans`
--     steps, each `refWO` step only **narrows** the type, so the net
--     effect is `τ <: δ[l]`. When `assignWO` is then used to write a
--     `τ₂`-typed value with `τ₂ <: τ`, transitivity gives `τ₂ <: δ[l]`, so
--     by subsumption the value written also has type `δ[l]` — exactly what
--     `δ ⊢ ρ` requires at `l` after the step. Since `Ref` is unchanged and
--     still invariant, a location's **declared** type `δ[l]` is never
--     altered, only the type of the (always compatible) value stored
--     there, so `δ ⊢ ρ` is preserved exactly as before.

--  ### A Bit of History

--  The challenge of subtyping mutable locations has an interesting
--  history. Early versions of the object-oriented programming language
--  Eiffel had the incorrect, covariant subtyping rule for references
--  (among other subtyping errors; see Cook (1989)).
--
--  The Java programming language employs the unsound rule as applied to
--  arrays of reference type:
--
--            τ₁ <: τ₂
--      --------------------  (array)
--      Array τ₁ <: Array τ₂
--
--  It addresses the unsoundness by inserting a dynamic check: the declared
--  type of the contents of an array is included in its run-time
--  representation, and any attempted run-time assignment to the array that
--  is not a subtype of this type (as would be the case in our problematic
--  example above) is rejected, resulting in a thrown exception. This
--  approach makes the type system simpler, but at the cost of run-time
--  overhead and the need to handle failures.

--  ## Additional Exercises

--  ### Exercise (5 stars): garbage_collector (Optional) ⭐⭐⭐⭐⭐

--  Challenge problem: modify our formalization to include an account of
--  garbage collection, and prove that it satisfies whatever nice
--  properties you can think to prove about it.

--  (End of exercise)

end STLCRef

-- Source revision: ab89878, committed 2026-12-04 17:52 UTC
