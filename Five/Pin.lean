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

public import Thresholds
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Pin (Erdős Problem #1011)

The upstream definition `Erdos1011.thresholds`, imported from `Thresholds`: the module of the
registered order-47 proof `prabhavag/erdos-1011-five-colour` that reproduces the definition and
its docstring word for word from `FormalConjectures/ErdosProblems/1011.lean` of
google-deepmind/formal-conjectures (see `NOTICE`). The two local transfer lemmas `upper_transfer`
and `lower_transfer` follow. `Five46/Challenge.lean` repeats the definition from Mathlib alone, so that
it depends on no other repository.

Version 0.2.0 carried its own verbatim copy of the definition in this file. Version 0.3.0 imports
the one constant instead, so that the theorems here, the bridge of `Five/Bridge.lean` and the
imported order-47 theorem all speak about the same `thresholds`; `Five46/Challenge.lean` still states
everything against its own copy, and the Comparator checks the two against each other.
-/

@[expose] public section

namespace Erdos1011

open SimpleGraph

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
