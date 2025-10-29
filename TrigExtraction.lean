import Extraction.Basic
import Lean.Elab.Term
import Lean.PrettyPrinter
open Lean Elab Term Meta PrettyPrinter

inductive SymbolLang where
  | Var (name : String) : SymbolLang
  | Add (left right : SymbolLang) : SymbolLang
  | Mul (left right : SymbolLang) : SymbolLang
  | Sin (arg : SymbolLang) : SymbolLang
  | Const (val : String) : SymbolLang
  | Other (stx : String) : SymbolLang
deriving Repr, BEq

def ASTSize (lang : SymbolLang) : Nat :=
  match lang with
  | .Var _ => 1
  | .Add left right => 1 + ASTSize left + ASTSize right
  | .Mul left right => 1 + ASTSize left + ASTSize right
  | .Sin arg => 1 + ASTSize arg
  | .Const _ => 1
  | .Other _ => 1

partial def TermCounter (t : Term) : Nat :=
  match t with
  | `(term| $left + $right) => 1 + TermCounter left + TermCounter right
  | `(term| $left - $right) => 1 + TermCounter left + TermCounter right
  | `(term| $left * $right) => 1 + TermCounter left + TermCounter right
  | `(term| $left / $right) => 1 + TermCounter left + TermCounter right
  | `(term| $left ^ $right) => 1 + TermCounter left + TermCounter right
  | `(term| sin $arg) => 1 + TermCounter arg
  | `(term| cos $arg) => 1 + TermCounter arg
  | `(term| tan $arg) => 1 + TermCounter arg
  | `(term| ($subterm)) => TermCounter subterm
  | _ => 1

partial def syntaxToSymbolLang (stx : Syntax) : MetaM SymbolLang := do
  match stx with
  | `(term| $left + $right) =>
    let leftAST ← syntaxToSymbolLang left
    let rightAST ← syntaxToSymbolLang right
    return .Add leftAST rightAST

  | `(term| $left * $right) =>
    let leftAST ← syntaxToSymbolLang left
    let rightAST ← syntaxToSymbolLang right
    return .Mul leftAST rightAST

  | `(term| sin $arg) =>
    let argAST ← syntaxToSymbolLang arg
    return .Sin argAST

  | `(term| $id:ident) =>
    return .Var id.getId.toString

  | `(term| $n:num) =>
    return .Const (toString n.getNat)

  | `(term| ($e)) =>
    syntaxToSymbolLang e

  | _ =>
    let prettyStx ← ppTerm ⟨stx⟩
    return .Other (prettyStx.pretty)

elab "termMatch" t:term : term => do
  return mkNatLit (TermCounter t)

elab "showRawElab " t:term : term => do
  let e ← elabTerm t none
  logInfo m!"{repr e}"
  return mkStrLit (toString (repr e))

elab "rawElabSize" t: term : term => do
  let e ← elabTerm t none
  return mkNatLit e.sizeWithoutSharing

elab "syntaxToAST " t:term : term => do
  let ast ← syntaxToSymbolLang t
  return mkStrLit (toString (repr ast))

elab "exprSyntaxToAST " t:term : term => do
  let e ← elabTerm t none
  let stx' ← delab e
  let ast ← syntaxToSymbolLang stx'
  return mkStrLit (toString (repr ast))

elab "getASTSize" t:term : term => do
  let e ← elabTerm t none
  let stx' ← delab e
  let ast ← syntaxToSymbolLang stx'
  let size := ASTSize ast
  return mkNatLit size

axiom R : Type
@[instance] axiom instCommRingR : Lean.Grind.CommRing R

axiom sin : Nat → R
axiom cos : Nat → R
axiom trig_identity : ∀ x, (cos x)^2 + (sin x)^2 + (cos x)^2 + (sin x)^2 + (cos x)^2 + (sin x)^2 + (cos x)^2 + (sin x)^2 + (cos x)^2 + (sin x)^2 = 5

grind_pattern trig_identity => cos x
grind_pattern trig_identity => sin x

-- example : (cos x + sin x)^2 = 2 * cos x * sin x + 1 :=
-- by grind

example : (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 = 5 := by
  grind

#check rawElabSize (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2
#check rawElabSize 5

example : (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 + (cos 1)^2 + (sin 1)^2 = 6 := by
  grind extract min_ast
  -- idk why this isn't working
