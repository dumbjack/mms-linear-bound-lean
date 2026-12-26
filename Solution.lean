/-
Copyright 2026 Hong Haomiao (dumbjack), formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib
import Solution.MomentsAndQuartic
import Solution.OutlierReduction
import Solution.JohnsonContraction

@[expose] public section

open Finset

namespace ManickamMiklosSinghiConjecture

/-- The number of `k`-element subsets of `Fin n` on which the real weights `x` have
nonnegative sum. -/
noncomputable def nonnegSubsetCount (n k : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) |>.card

/--
**Pokrovskiy (2015): the conjecture holds for $n \ge C k$ with an absolute constant $C$.**

We establish the linear bound with explicit constant $C = 200$, using the elementary
self-contained route combining:
1. Exact sampling-without-replacement moments, Cantelli's inequality, and the single skew
   quartic polynomial $P_{3/2}(t) = 1 - \frac{3}{2} t - \frac{3}{4} t^2 + \frac{1}{2} t^3 + \frac{3}{4} t^4$
   (`Solution.MomentsAndQuartic`, `Solution.OutlierReduction`);
2. Elementary $L^2$ contraction of the Johnson down operator $D_{k \to s}$ and a 1-layer Abel
   double-counting closure for the heavy-positive outlier regime (`Solution.JohnsonContraction`).
-/
theorem manickam_miklos_singhi_conjecture.variants.pokrovskiy :
    ∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ k → C * k ≤ n → ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x := by
  refine ⟨200, ?_⟩
  intro n k hk hn x hx
  have hcard : (univ : Finset (Fin n)).card = n := Finset.card_univ.trans (Fintype.card_fin n)
  have hcount : nonnegSubsetCount n k x = MMSLinear.nonnegSubsetCountOn (univ : Finset (Fin n)) k x := by
    classical
    unfold nonnegSubsetCount MMSLinear.nonnegSubsetCountOn
    congr 1
  rw [hcount]
  have hn' : 200 * k ≤ (univ : Finset (Fin n)).card := by omega
  by_cases hk1 : k = 1
  · subst hk1
    have h1 := MMSLinear.mms_k_one (univ : Finset (Fin n)) (by omega) x hx
    simpa [hcard] using h1
  · have hk2 : 2 ≤ k := by omega
    rcases MMSLinear.heavy_positive_or_mms (univ : Finset (Fin n)) k hk2 hn' x hx with
      hmms | ⟨i₀, hi₀, y, hy_eq, hyi, hy_sum, hy_sq⟩
    · simpa [hcard] using hmms
    · have hheavy := MMSLinear.mms_of_heavy_positive (univ : Finset (Fin n)) k hk2 hn' i₀ hi₀ y hyi hy_sum hy_sq
      rw [hcard, hy_eq] at hheavy
      exact hheavy

end ManickamMiklosSinghiConjecture
