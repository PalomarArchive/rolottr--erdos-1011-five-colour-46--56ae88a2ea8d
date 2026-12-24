module

public import Five

/-!
# Solution: Erdős Problem #1011 — the five-colour triangle threshold at order 46

Proves the seven theorems stated in `Five46/Challenge.lean`. Each proof applies the corresponding
backing theorem of the project: `surplus_thm`, `smallSides_thm`, `descend_thm`, `Five.Example.lower_thm`
and `exact46_thm` of `Five/Structure.lean`, `sides47_thm` of `Five/Sides47.lean`, and
`exact46_bridge_thm` of `Five/Bridge.lean`, over the pinned `Erdos1011.thresholds` definition imported
by `Five/Pin.lean`. The statements are the same as in `Five46/Challenge.lean`, in the same `variable`
contexts, and the definitions they mention (`Ind`, `nb`, `cut`, `hit`, `Exp`, `Cost`, `NoTwo`) are those
of the files whose text `Five46/Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide`
in this file or in anything it imports, and the seven theorems depend only on `propext`,
`Classical.choice` and `Quot.sound` (`tools/lean_gate.py` checks this out of band).

Six of the seven theorems are proved in this repository alone over Mathlib: `Five.surplus`,
`Five.smallSides`, `Five.sides47`, `Five.descend`, `Five.Example.lower` and `Five.exact46_of_at47`.
Only `Five.exact46` rests on the order-47 theorem imported from the registered proof
`prabhavag/erdos-1011-five-colour` (Palomar Registry `PALOMAR-2026-11-28-000008`): `Five/Bridge.lean`
takes its `n = 47` instance, the membership `Five.at47_thm : 426 ∈ Erdos1011.thresholds 5 47`, which is
not a theorem of this repository and is not among the compared theorems, and combines it with the
descent and the witness. `Five.exact46_of_at47` is the conditional statement that `Five.exact46` had in
versions 0.1.0 and 0.2.0; it is an implication proved over Mathlib alone (`Five.exact46_thm`) and is a
corollary of the unconditional theorem.
-/

@[expose] public section

namespace Five

section Surplus

open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R X : Finset V}

/-- Proved from `surplus_thm` (`Five/Structure.lean`); the statement is that of `Five46/Challenge.lean`. -/
theorem surplus (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hs : 8 ≤ R.card) :
    Cost G P Q R ≤ P.card*Q.card + (R.card*(R.card-4)-1) :=
  surplus_thm ht hn hp hq hs

end Surplus

section SmallSides

open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R A B X Y : Finset V}
variable [Fintype V]

/-- Proved from `smallSides_thm` (`Five/Structure.lean`); the statement is that of `Five46/Challenge.lean`. -/
theorem smallSides {G : SimpleGraph (Fin 46)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber)
    (hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19) : G.edgeSet.ncard ≤ 405 :=
  smallSides_thm ht hc hs

end SmallSides

section Sides47

open Finset SimpleGraph

/-- Proved from `sides47_thm` (`Five/Sides47.lean`); the statement is that of `Five46/Challenge.lean`. -/
theorem sides47 {G : SimpleGraph (Fin 47)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber) {P Q R : Finset (Fin 47)} (hl : Ind G P) (hr : Ind G Q)
    (hd : Disjoint P Q) (hrest : R = univ \ (P ∪ Q))
    (hbest : ∀ X Y : Finset (Fin 47), Ind G X → Ind G Y → Disjoint X Y →
      X.card + Y.card ≤ P.card + Q.card)
    (hs : 8 ≤ R.card) : G.edgeSet.ncard ≤ 424 :=
  sides47_thm ht hc hl hr hd hrest hbest hs

end Sides47

section Descend

open SimpleGraph
variable {n : ℕ}

/-- Proved from `descend_thm` (`Five/Structure.lean`); the statement is that of `Five46/Challenge.lean`. -/
theorem descend (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    406 ∈ Erdos1011.thresholds 5 46 :=
  descend_thm prev

end Descend

end Five

section Lower

open SimpleGraph

namespace Five.Example

/-- Proved from `lower_thm` (`Five/Structure.lean`); the statement is that of `Five46/Challenge.lean`. -/
theorem lower {m : ℕ} (hm : m ∈ Erdos1011.thresholds 5 46) : 406 ≤ m :=
  lower_thm hm

end Five.Example

end Lower

/-- Proved from `exact46_bridge_thm` (`Five/Bridge.lean`), which combines the imported order-47
theorem with `Five.descend_thm` and `Five.Example.lower_thm`; the statement is that of
`Five46/Challenge.lean`. -/
theorem Five.exact46 : IsLeast (Erdos1011.thresholds 5 46) 406 :=
  Five.exact46_bridge_thm

section ConditionalForm

open SimpleGraph

/-- Proved from `exact46_thm` (`Five/Structure.lean`) over Mathlib alone; the statement is that of
`Five46/Challenge.lean`. -/
theorem Five.exact46_of_at47 (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    IsLeast (Erdos1011.thresholds 5 46) 406 :=
  Five.exact46_thm prev

end ConditionalForm

end
