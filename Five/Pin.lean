/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Pin (Erdős Problem #1011)

The upstream definition `Erdos1011.thresholds`, copied word for word from
`FormalConjectures/ErdosProblems/1011.lean` of google-deepmind/formal-conjectures at commit
`ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (see `NOTICE`), followed by the two local transfer
lemmas `upper_transfer` and `lower_transfer`. `Challenge.lean` repeats the definition.
-/

@[expose] public section

namespace Erdos1011

open SimpleGraph

/-- Edge thresholds that force a triangle in every $n$-vertex graph of chromatic number at least
$r$. -/
def thresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n),
    m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

theorem upper_transfer {n U : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), 5 ≤ G.chromaticNumber →
      G.CliqueFree 3 → G.edgeSet.ncard ≤ U) : U + 1 ∈ thresholds 5 n :=
  fun G he hc ht => Nat.not_succ_le_self U (he.trans (h G hc ht))

theorem lower_transfer {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : 5 ≤ G.chromaticNumber) (ht : G.CliqueFree 3)
    {m : ℕ} (hm : m ∈ thresholds 5 n) : G.edgeSet.ncard < m :=
  lt_of_not_ge fun he => hm G he hc ht

end Erdos1011

end
