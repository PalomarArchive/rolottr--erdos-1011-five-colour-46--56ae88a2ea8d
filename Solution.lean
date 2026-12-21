module

public import Five

/-!
# Solution: Erdős Problem #1011 — the five-colour triangle threshold at order 46

Proves the five theorems stated in `Challenge.lean`. Each proof applies the corresponding
backing theorem of the project, all declared in `Five/Structure.lean`: `surplus_thm`,
`smallSides_thm`, `descend_thm`, `Five.Example.lower_thm` and `Five.exact46_thm`, over the
pinned `Erdos1011.thresholds` definition of `Five/Pin.lean`. The statements are the same as in
`Challenge.lean`, in the same `variable` contexts, and the definitions they mention
(`Erdos1011.thresholds`, `Ind`, `nb`, `cut`, `hit`, `Exp`, `Cost`, `NoTwo`) are those of the
files whose text `Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide` in
this file or in anything it imports, and the five theorems depend only on `propext`,
`Classical.choice` and `Quot.sound` (`tools/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Five

section Surplus

open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R X : Finset V}

/-- Proved from `surplus_thm` (`Five/Structure.lean`); the statement is that of `Challenge.lean`. -/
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

/-- Proved from `smallSides_thm` (`Five/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem smallSides {G : SimpleGraph (Fin 46)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber)
    (hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19) : G.edgeSet.ncard ≤ 405 :=
  smallSides_thm ht hc hs

end SmallSides

section Descend

open SimpleGraph
variable {n : ℕ}

/-- Proved from `descend_thm` (`Five/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem descend (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    406 ∈ Erdos1011.thresholds 5 46 :=
  descend_thm prev

end Descend

end Five

section Lower

open SimpleGraph

namespace Five.Example

/-- Proved from `lower_thm` (`Five/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem lower {m : ℕ} (hm : m ∈ Erdos1011.thresholds 5 46) : 406 ≤ m :=
  lower_thm hm

end Five.Example

end Lower

/-- Proved from `Five.exact46_thm` (`Five/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem Five.exact46 (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    IsLeast (Erdos1011.thresholds 5 46) 406 :=
  Five.exact46_thm prev

end
