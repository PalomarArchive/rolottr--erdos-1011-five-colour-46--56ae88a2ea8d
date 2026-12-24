module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Challenge: Erdős Problem #1011 — the five-colour triangle threshold at order 46

[Erdős Problem #1011](https://www.erdosproblems.com/1011) asks for the least number of edges that
forces a triangle in every `n`-vertex graph of chromatic number at least `r`. Write `T(r, n)` for
the set of all such thresholds. In Lean it is `Erdos1011.thresholds r n`, the definition of
[`FormalConjectures/ErdosProblems/1011.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1011.lean)
of google-deepmind/formal-conjectures (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), copied
word for word. The problem is open in general and is **not** claimed here.

This file states the seven theorems of the repository that the Comparator checks against their proofs;
each is left as a `sorry` here and proved in `Five46/Solution.lean`. The definitions they mention are
copied word for word from the project file `Five/Structure.lean`, each inside the `variable` context
of its source block, so that this file depends on Mathlib only.

| Declaration | Meaning |
|---|---|
| `Five.surplus` | for a triangle-free `G` and any vertex sets `P`, `Q`, `R` with `s = R.card ≥ 8`, where every independent subset of `R` hits `P` and hits `Q` (`Exp`) and `R` is not the union of two independent sets (`NoTwo`), the sum `Cost G P Q R = cut G P Q + cut G P R + cut G Q R` of the adjacency counts from `P` to `Q`, from `P` to `R` and from `Q` to `R` is at most `P.card * Q.card + s * (s - 4) - 1`; no partition of the vertices and no disjointness of `P`, `Q`, `R` is assumed (when `P` and `Q` are disjoint independent sets and `R` is the rest of the vertices, the sum is the number of edges with an endpoint outside `R`) |
| `Five.smallSides` | a triangle-free graph on `Fin 46` with chromatic number ≥ `5` and no independent set of `20` vertices has at most `405` edges |
| `Five.sides47` | a triangle-free graph on `Fin 47` with chromatic number ≥ `5` whose maximal pair `P`, `Q` of disjoint independent sets leaves at least `8` vertices has at most `424` edges |
| `Five.descend` | if `426 ∈ T(5, 47)` then `406 ∈ T(5, 46)` |
| `Five.Example.lower` | every `m ∈ T(5, 46)` satisfies `406 ≤ m` (the witness graph `Five.Example.W` is triangle-free, needs five colours and has `405` edges) |
| `Five.exact46` | `406` is the least element of `T(5, 46)` |
| `Five.exact46_of_at47` | if `426 ∈ T(5, 47)`, then `406` is the least element of `T(5, 46)`; this is the statement that `Five.exact46` had in versions 0.1.0 and 0.2.0 |

Six of the seven are proved in this repository over Mathlib alone. `Five.exact46` uses in addition the
order-47 theorem of Prabhav Agrawal, imported in `Five46/Solution.lean` from the registered proof
`prabhavag/erdos-1011-five-colour` (Palomar Registry `PALOMAR-2026-11-28-000008`); only its `n = 47`
instance enters, as the membership `426 ∈ T(5, 47)`, an input to the proof and not a theorem of this
repository.

The values `f_5(n)` for `25 ≤ n ≤ 45` are not proved in this repository: `25 ≤ n ≤ 43` remain open,
and `n = 44` and `n = 45` are claimed by a record of 24 December 2026 (H. Kim, Zenodo
`10.5281/zenodo.25587089`; not checked here). The general problem stays open.
-/

@[expose] public section

/-! ## The upstream definition, verbatim from `Five/Pin.lean` (version 0.2.0) -/

namespace Erdos1011

open SimpleGraph

/-- Edge thresholds that force a triangle in every $n$-vertex graph of chromatic number at least
$r$. -/
def thresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n),
    m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

end Erdos1011

namespace Five

/-! ## The definitions the statements reach, verbatim from `Five/Structure.lean` -/

section Definitions

open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R A B X Y : Finset V}

def Ind (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ¬ G.Adj x y

def nb (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) :=
  A.filter (G.Adj x)

/-- For vertex sets `A` and `B`, the sum over `x ∈ A` of the number of neighbours of `x` in `B`:
the count of adjacent pairs in `A × B`. -/
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  ∑ x ∈ A, (nb G B x).card

noncomputable def hit (G : SimpleGraph V) (P I : Finset V) : Finset V := by
  classical
  exact P.filter fun x => ∃ y ∈ I, G.Adj x y

def Exp (G : SimpleGraph V) (R P : Finset V) :=
  ∀ I ⊆ R, Ind G I → I.card ≤ (hit G P I).card

/-- `cut G P Q + cut G P R + cut G Q R`: the sum of the adjacency counts from `P` to `Q`, from `P`
to `R` and from `Q` to `R`. For disjoint independent sets `P`, `Q` and the remaining vertices `R`
this is the number of edges with an endpoint outside `R`. -/
def Cost (G : SimpleGraph V) [DecidableRel G.Adj] (P Q R : Finset V) :=
  cut G P Q + cut G P R + cut G Q R

def NoTwo (G : SimpleGraph V) (R : Finset V) :=
  ∀ A ⊆ R, ∀ B ⊆ R, Ind G A → Ind G B → A ∪ B ≠ R

end Definitions

section Surplus

open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R X : Finset V}

/-- The statement of `surplus_thm` (`Five/Structure.lean`), copied word for word. -/
theorem surplus (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hs : 8 ≤ R.card) :
    Cost G P Q R ≤ P.card*Q.card + (R.card*(R.card-4)-1) := by
  sorry

end Surplus

section SmallSides

open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R A B X Y : Finset V}
variable [Fintype V]

/-- The statement of `smallSides_thm` (`Five/Structure.lean`), copied word for word. -/
theorem smallSides {G : SimpleGraph (Fin 46)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber)
    (hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19) : G.edgeSet.ncard ≤ 405 := by
  sorry

end SmallSides

section Sides47

open Finset SimpleGraph

/-- The statement of `sides47_thm` (`Five/Sides47.lean`), copied word for word. -/
theorem sides47 {G : SimpleGraph (Fin 47)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber) {P Q R : Finset (Fin 47)} (hl : Ind G P) (hr : Ind G Q)
    (hd : Disjoint P Q) (hrest : R = univ \ (P ∪ Q))
    (hbest : ∀ X Y : Finset (Fin 47), Ind G X → Ind G Y → Disjoint X Y →
      X.card + Y.card ≤ P.card + Q.card)
    (hs : 8 ≤ R.card) : G.edgeSet.ncard ≤ 424 := by
  sorry

end Sides47

section Descend

open SimpleGraph
variable {n : ℕ}

/-- The statement of `descend_thm` (`Five/Structure.lean`), copied word for word. -/
theorem descend (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    406 ∈ Erdos1011.thresholds 5 46 := by
  sorry

end Descend

end Five

section Lower

open SimpleGraph

namespace Five.Example

/-- The statement of `lower_thm` (`Five/Structure.lean`), copied word for word. -/
theorem lower {m : ℕ} (hm : m ∈ Erdos1011.thresholds 5 46) : 406 ≤ m := by
  sorry

end Five.Example

end Lower

/-- The statement of `exact46_bridge_thm` (`Five/Bridge.lean`), copied word for word. -/
theorem Five.exact46 : IsLeast (Erdos1011.thresholds 5 46) 406 := by
  sorry

/-- The statement of `Five.exact46_thm` (`Five/Structure.lean`), copied word for word. -/
theorem Five.exact46_of_at47 (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    IsLeast (Erdos1011.thresholds 5 46) 406 := by
  sorry

end
