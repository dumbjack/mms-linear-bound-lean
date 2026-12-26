module

public import Solution.MomentsAndQuartic

/-!
# Outlier Reduction: Negative-Cantelli and Single Skew Quartic for C = 200

This module proves that for any `k ≥ 2`, `200 * k ≤ |V|`, and zero-sum weight vector `x : α → ℝ`
on `V`:
- If `x` has a large negative entry (`x i₀ ≤ -3/4` after `ℓ²`-normalization), Cantelli's
  inequality on `V \ {i₀}` already gives the full MMS bound `(n - 1).choose (k - 1)`.
- If all normalized entries satisfy `-3/4 ≤ x i ≤ 1/2`, the single skew quartic polynomial
  `P_{3/2}(t) = (3/2)t + 2t^2 - (1/2)t^3 - t^4 ≤ 2 * 1_{t ≥ 0}` with `λ = 3/2` already gives
  the full MMS bound.
- Consequently, either the MMS bound holds immediately, or after positive rescaling there is
  a heavy positive vertex `i₀ ∈ V` with `y i₀ = 1`, `∑_{i ∈ V \ {i₀}} y i = -1`, and
  `∑_{i ∈ V \ {i₀}} (y i)^2 ≤ 3`.
-/

@[expose] public section

open Finset BigOperators

namespace MMSLinear

/-! ### Base case `k = 1`, scaling invariance, and vertex splitting -/

/-- Base case `k = 1`: any zero-sum vector on a nonempty finite set has at least one
nonnegative entry, hence at least `1 = (n - 1).choose 0` nonnegative 1-subset. -/
theorem mms_k_one {α : Type*} [DecidableEq α] (V : Finset α) (hn : 1 ≤ V.card)
    (x : α → ℝ) (hzero : ∑ i ∈ V, x i = 0) :
    (V.card - 1).choose 0 ≤ nonnegSubsetCountOn V 1 x := by
  classical
  rw [Nat.choose_zero_right, nonnegSubsetCountOn_eq_card_filter]
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∃ i ∈ V, 0 ≤ x i := by
    by_contra h
    push Not at h
    have hlt : ∑ i ∈ V, x i < 0 := Finset.sum_neg (fun i hi => h i hi) hne
    linarith
  obtain ⟨i, hi, hxi⟩ := hex
  have hmem : ({i} : Finset α) ∈ (V.powersetCard 1).filter (fun S => 0 ≤ ∑ j ∈ S, x j) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.singleton_subset_iff.mpr hi, Finset.card_singleton i⟩, by simpa using hxi⟩
  exact Finset.card_pos.mpr ⟨{i}, hmem⟩

/-- Splitting `nonnegSubsetCountOn V k x` into `k`-subsets containing `i₀` and those avoiding `i₀`. -/
lemma nonnegSubsetCountOn_split {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (i₀ : α) (hi₀ : i₀ ∈ V) (x : α → ℝ) :
    letI := Classical.decPred (fun T : Finset α => 0 ≤ x i₀ + ∑ i ∈ T, x i)
    nonnegSubsetCountOn V k x =
      (((V.erase i₀).powersetCard (k - 1)).filter (fun T => 0 ≤ x i₀ + ∑ i ∈ T, x i)).card +
      nonnegSubsetCountOn (V.erase i₀) k x := by
  classical
  rw [nonnegSubsetCountOn_eq_card_filter, nonnegSubsetCountOn_eq_card_filter]
  set F := (V.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)
  have hpart : (F.filter (fun S => i₀ ∈ S)).card + (F.filter (fun S => i₀ ∉ S)).card = F.card :=
    Finset.card_filter_add_card_filter_not _
  have h1 : (F.filter (fun S => i₀ ∈ S)).card =
      (((V.erase i₀).powersetCard (k - 1)).filter (fun T => 0 ≤ x i₀ + ∑ i ∈ T, x i)).card := by
    refine Finset.card_bij (fun S _ => S.erase i₀) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.erase_subset_erase i₀ hS.1.1.1, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hS.2, hS.1.1.2]
      · have hsum : ∑ i ∈ S, x i = x i₀ + ∑ i ∈ S.erase i₀, x i :=
          (Finset.add_sum_erase S x hS.2).symm
        linarith [hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hnot : i₀ ∉ T := fun h => (Finset.mem_erase.mp (hT.1.1 h)).1 rfl
      refine ⟨insert i₀ T, ?_, Finset.erase_insert hnot⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.insert_subset hi₀ (hT.1.1.trans (Finset.erase_subset i₀ V)), ?_⟩, ?_⟩,
        Finset.mem_insert_self i₀ T⟩
      · rw [Finset.card_insert_of_notMem hnot, hT.1.2]; omega
      · rw [Finset.sum_insert hnot]; exact hT.2
  have h2 : (F.filter (fun S => i₀ ∉ S)).card =
      (((V.erase i₀).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card := by
    congr 1
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  omega

/-- Monotonicity of `nonnegSubsetCountOn` when removing a single element `i₀`. -/
lemma nonnegSubsetCountOn_erase_le {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (i₀ : α) (hi₀ : i₀ ∈ V) (x : α → ℝ) :
    nonnegSubsetCountOn (V.erase i₀) k x ≤ nonnegSubsetCountOn V k x := by
  have h := nonnegSubsetCountOn_split V k hk i₀ hi₀ x
  omega

/-! ### Negative-Cantelli bound for `min_i x_i ≤ -3/4` -/

/-- If `k ≥ 2`, `200 * k ≤ |V|`, `∑ x = 0`, `∑ x^2 = 1`, and some `x i₀ ≤ -3/4`,
then Cantelli's inequality on `V \ {i₀}` already yields the full MMS bound. -/
theorem mms_of_large_neg {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hn : 200 * k ≤ V.card) (x : α → ℝ)
    (hzero : ∑ i ∈ V, x i = 0) (hsq : ∑ i ∈ V, (x i) ^ 2 = 1)
    (i₀ : α) (hi₀ : i₀ ∈ V) (hneg : x i₀ ≤ -(3 / 4 : ℝ)) :
    (V.card - 1).choose (k - 1) ≤ nonnegSubsetCountOn V k x := by
  classical
  set n := V.card
  set U := V.erase i₀
  have hU_card : U.card = n - 1 := Finset.card_erase_of_mem hi₀
  have hU2 : 2 ≤ U.card := by omega
  have hU1 : 1 ≤ U.card := by omega
  have hkU : k ≤ U.card := by omega
  set q : ℝ := -x i₀
  have hq : (3 / 4 : ℝ) ≤ q := by linarith
  have hsumU : ∑ i ∈ U, x i = q := by
    have h1 : x i₀ + ∑ i ∈ U, x i = ∑ i ∈ V, x i := Finset.add_sum_erase V x hi₀
    linarith
  have hsqU : ∑ i ∈ U, (x i) ^ 2 = 1 - q ^ 2 := by
    have h1 : (x i₀) ^ 2 + ∑ i ∈ U, (x i) ^ 2 = ∑ i ∈ V, (x i) ^ 2 :=
      Finset.add_sum_erase V (fun i => (x i) ^ 2) hi₀
    have hq2 : (x i₀) ^ 2 = q ^ 2 := by simp only [q]; ring
    linarith
  set Ω := U.powersetCard k
  have hΩ_card : Ω.card = (n - 1).choose k := by rw [Finset.card_powersetCard, hU_card]
  have hΩ_ne : Ω.Nonempty := Finset.card_pos.mp (by rw [hΩ_card]; exact Nat.choose_pos (by omega))
  have hΩ_pos : (0 : ℝ) < ((n - 1).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn1_pos : (0 : ℝ) < (U.card : ℝ) := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU2
    linarith
  have hn2_pos : (0 : ℝ) < (U.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU2
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set N : ℝ := (Ω.card : ℝ)
  set μ : ℝ := (∑ S ∈ Ω, ∑ i ∈ S, x i) / N
  set v : ℝ := (∑ S ∈ Ω, ((∑ i ∈ S, x i) - μ) ^ 2) / N
  have hμ_eq : μ = ((k : ℝ) / (U.card : ℝ)) * q := by
    have h1 := subsetSum_moment_1 U k hU1 hkU x
    simp only [μ, N, Ω, Finset.card_powersetCard]
    rw [h1, hsumU]
  have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
  have hv_le : v ≤ ((k : ℝ) / (U.card : ℝ)) * (1 - q ^ 2) := by
    have hvar := subsetSum_variance_le U k hU2 hkU x
    have hvar' : v ≤ ((k : ℝ) * ((U.card : ℝ) - k) / ((U.card : ℝ) * ((U.card : ℝ) - 1))) *
        (1 - q ^ 2) := by
      simpa only [v, μ, N, Ω, hsqU] using hvar
    have hfac : (k : ℝ) * ((U.card : ℝ) - k) / ((U.card : ℝ) * ((U.card : ℝ) - 1)) ≤
        (k : ℝ) / (U.card : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn1_pos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hku : 0 ≤ (k : ℝ) * (U.card : ℝ) := by positivity
      nlinarith
    have h1q : 0 ≤ 1 - q ^ 2 := by
      rw [← hsqU]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    exact hvar'.trans (mul_le_mul_of_nonneg_right hfac h1q)
  have hcant := cantelli_nonneg Ω hΩ_ne (fun S => ∑ i ∈ S, x i) hμ_pos
  -- Show μ^2 / (μ^2 + v) ≥ k / (n - k)
  have hn_r : (200 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hU_r : (U.card : ℝ) = (n : ℝ) - 1 := by
    rw [hU_card, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hv_nn : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hden_pos : 0 < μ ^ 2 + v := by positivity
  have hratio : (k : ℝ) / ((n : ℝ) - k) ≤ μ ^ 2 / (μ ^ 2 + v) := by
    rw [div_le_div_iff₀ hnk_pos hden_pos]
    have h1 : (k : ℝ) * v ≤ (k : ℝ) * (((k : ℝ) / ((n : ℝ) - 1)) * (1 - q ^ 2)) := by
      rw [← hU_r]; exact mul_le_mul_of_nonneg_left hv_le hk_pos.le
    have h2 : μ ^ 2 * ((n : ℝ) - 2 * k) =
        ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 * q ^ 2 * ((n : ℝ) - 2 * k) := by
      rw [hμ_eq, hU_r]; ring
    have h3 : (k : ℝ) * (((k : ℝ) / ((n : ℝ) - 1)) * (1 - q ^ 2)) ≤
        ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 * q ^ 2 * ((n : ℝ) - 2 * k) := by
      have hn1_pos' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hsq_pos : 0 < ((n : ℝ) - 1) ^ 2 := by positivity
      have hq2 : (9 / 16 : ℝ) ≤ q ^ 2 := by nlinarith
      have hpoly : ((n : ℝ) - 1) * (1 - q ^ 2) ≤ q ^ 2 * ((n : ℝ) - 2 * k) := by
        nlinarith
      have hscale : (k : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2 ≥ 0 := by positivity
      have hlhs : (k : ℝ) * (((k : ℝ) / ((n : ℝ) - 1)) * (1 - q ^ 2)) =
          ((k : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2) * (((n : ℝ) - 1) * (1 - q ^ 2)) := by
        field_simp [hn1_pos'.ne']
      have hrhs : ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 * q ^ 2 * ((n : ℝ) - 2 * k) =
          ((k : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2) * (q ^ 2 * ((n : ℝ) - 2 * k)) := by
        field_simp [hn1_pos'.ne']
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hpoly hscale
    nlinarith
  have hprob : (k : ℝ) / ((n : ℝ) - k) ≤
      ((Ω.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) / N := hratio.trans hcant
  -- Multiply by N = (n - 1).choose k and use k * (n - 1).choose k = (n - k) * (n - 1).choose (k - 1)
  have hN_eq : N = ((n - 1).choose k : ℝ) := by simp only [N, hΩ_card]
  rw [hN_eq, le_div_iff₀ hΩ_pos] at hprob
  have hch_id : (k : ℝ) * ((n - 1).choose k : ℝ) =
      ((n : ℝ) - k) * ((n - 1).choose (k - 1) : ℝ) := by
    have hnat : ((n - 1).choose k) * k = (n - k) * ((n - 1).choose (k - 1)) := by
      have hk1 : (k - 1) + 1 = k := by omega
      have h1 := Nat.choose_succ_right_eq (n - 1) (k - 1)
      rw [hk1] at h1
      have hsub : n - 1 - (k - 1) = n - k := by omega
      rw [hsub] at h1
      linarith [mul_comm ((n - 1).choose (k - 1)) (n - k)]
    have hnat' : k * ((n - 1).choose k) = (n - k) * ((n - 1).choose (k - 1)) := by
      linarith [mul_comm k ((n - 1).choose k)]
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (by omega : k ≤ n)
    rw [← hcast]
    exact_mod_cast hnat'
  have hU_ge : ((n - 1).choose (k - 1) : ℝ) ≤ (nonnegSubsetCountOn U k x : ℝ) := by
    rw [nonnegSubsetCountOn_eq_card_filter]
    have hmul : ((k : ℝ) / ((n : ℝ) - k)) * ((n - 1).choose k : ℝ) =
        ((n - 1).choose (k - 1) : ℝ) := by
      field_simp [hnk_pos.ne']
      linarith [hch_id]
    linarith
  have hU_nat : (n - 1).choose (k - 1) ≤ nonnegSubsetCountOn U k x := by
    exact_mod_cast hU_ge
  exact hU_nat.trans (nonnegSubsetCountOn_erase_le V k (by omega) i₀ hi₀ x)

/-! ### Single Skew Quartic bound for `-3/4 ≤ x_i ≤ 1/2` -/

private lemma skew_coeff_bounds (n k : ℝ) (hk : 2 ≤ k) (hn : 200 * k ≤ n) :
    let m2 : ℝ := k * (n - k) / (n * (n - 1))
    let c3 : ℝ := k * (n - k) * (n - 2 * k) / (n * (n - 1) * (n - 2))
    let c4 : ℝ := k * (n - k) * (n ^ 2 + n - 6 * k * n + 6 * k ^ 2) /
      (n * (n - 1) * (n - 2) * (n - 3))
    let c22 : ℝ := 3 * k * (k - 1) * (n - k) * (n - k - 1) /
      (n * (n - 1) * (n - 2) * (n - 3))
    let r : ℝ := c3 / (3 * c4)
    0 < c4 ∧ 1 / 4 ≤ r ∧ r ≤ 2 / 5 ∧
    199 / 200 * (k / n) ≤ m2 ∧ c4 ≤ k / n ∧ c22 ≤ 3 / 200 * (k / n) := by
  intro m2 c3 c4 c22 r
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hn2_pos : 0 < n - 2 := by linarith
  have hn3_pos : 0 < n - 3 := by linarith
  have hnk_pos : 0 < n - k := by linarith
  have hk_pos : 0 < k := by linarith
  have hpoly4_pos : 0 < n ^ 2 + n - 6 * k * n + 6 * k ^ 2 := by nlinarith
  have hc4_pos : 0 < c4 := by positivity
  have hr_eq : r = (n - 2 * k) * (n - 3) / (3 * (n ^ 2 + n - 6 * k * n + 6 * k ^ 2)) := by
    simp only [r, c3, c4]
    field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hn3_pos.ne', hnk_pos.ne', hk_pos.ne',
      hpoly4_pos.ne']
  have hr_lo : (1 / 4 : ℝ) ≤ r := by
    rw [hr_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hr_hi : r ≤ (2 / 5 : ℝ) := by
    rw [hr_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm2_ge : (199 / 200 : ℝ) * (k / n) ≤ m2 := by
    have hm2_fac : m2 = (k / n) * ((n - k) / (n - 1)) := by
      simp only [m2]; rw [mul_div_mul_comm]
    have hfrac : (199 / 200 : ℝ) ≤ (n - k) / (n - 1) := by
      rw [div_le_div_iff₀ (by norm_num) hn1_pos]; linarith
    rw [hm2_fac, mul_comm (199 / 200 : ℝ)]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hc4_le : c4 ≤ k / n := by
    have hc4_fac : c4 = (k / n) *
        ((n - k) * (n ^ 2 + n - 6 * k * n + 6 * k ^ 2) / ((n - 1) * (n - 2) * (n - 3))) := by
      simp only [c4]; field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hn3_pos.ne']
    have hfrac : (n - k) * (n ^ 2 + n - 6 * k * n + 6 * k ^ 2) /
        ((n - 1) * (n - 2) * (n - 3)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hdiff : (n - 1) * (n - 2) * (n - 3) -
          (n - k) * (n ^ 2 + n - 6 * k * n + 6 * k ^ 2) =
          (k - 1) * (7 * n ^ 2 - (12 * k + 11) * n + 6 * (k ^ 2 + k + 1)) := by ring
      have hq : 0 ≤ 7 * n ^ 2 - (12 * k + 11) * n + 6 * (k ^ 2 + k + 1) := by nlinarith
      have hprod : 0 ≤ (k - 1) * (7 * n ^ 2 - (12 * k + 11) * n + 6 * (k ^ 2 + k + 1)) :=
        mul_nonneg (by linarith) hq
      linarith
    rw [hc4_fac]
    calc (k / n) * _ ≤ (k / n) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = k / n := mul_one _
  have hc22_le : c22 ≤ (3 / 200 : ℝ) * (k / n) := by
    have hc22_fac : c22 = (k / n) *
        ((3 * (k - 1) / (n - 3)) * ((n - k) / (n - 1)) * ((n - k - 1) / (n - 2))) := by
      simp only [c22]; field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hn3_pos.ne']
    have hf1 : 3 * (k - 1) / (n - 3) ≤ 3 / 200 := by
      rw [div_le_div_iff₀ hn3_pos (by norm_num)]; linarith
    have hf2 : (n - k) / (n - 1) ≤ 1 := by rw [div_le_one hn1_pos]; linarith
    have hf3 : (n - k - 1) / (n - 2) ≤ 1 := by rw [div_le_one hn2_pos]; linarith
    have hf2_nn : 0 ≤ (n - k) / (n - 1) := div_nonneg (by linarith) hn1_pos.le
    have hf3_nn : 0 ≤ (n - k - 1) / (n - 2) := div_nonneg (by linarith) hn2_pos.le
    have hprod : (3 * (k - 1) / (n - 3)) * ((n - k) / (n - 1)) * ((n - k - 1) / (n - 2)) ≤
        3 / 200 := by
      calc _ ≤ (3 / 200 : ℝ) * 1 * 1 :=
            mul_le_mul (mul_le_mul hf1 hf2 hf2_nn (by norm_num)) hf3 hf3_nn (by norm_num)
        _ = 3 / 200 := by ring
    rw [hc22_fac, mul_comm (3 / 200 : ℝ)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  exact ⟨hc4_pos, hr_lo, hr_hi, hm2_ge, hc4_le, hc22_le⟩

private lemma skew_arith_helper (kn m2 c3 c4 c22 S3 S4 r : ℝ)
    (hkn : 0 < kn) (hc4 : 0 < c4) (hc3 : c3 = 3 * c4 * r)
    (hS43 : S4 + r * S3 ≤ 9 / 20)
    (hm2 : 199 / 200 * kn ≤ m2) (hc4_le : c4 ≤ kn) (hc22_le : c22 ≤ 3 / 200 * kn) :
    2 * kn ≤ 2 * (3 / 2 : ℝ) ^ 2 * m2 - (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 * (c3 * S3) -
      (3 / 2 : ℝ) ^ 4 * (c4 * S4 + c22) := by
  have hcomb : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 * (c3 * S3) + (3 / 2 : ℝ) ^ 4 * (c4 * S4) =
      (81 / 16 : ℝ) * c4 * (S4 + r * S3) := by
    rw [hc3]; ring
  have hcomb_le : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 * (c3 * S3) + (3 / 2 : ℝ) ^ 4 * (c4 * S4) ≤
      (729 / 320 : ℝ) * c4 := by
    rw [hcomb]
    have h := mul_le_mul_of_nonneg_left hS43 (by positivity : (0 : ℝ) ≤ (81 / 16 : ℝ) * c4)
    linarith
  linarith

/-- If `k ≥ 2`, `200 * k ≤ |V|`, `∑ x = 0`, `∑ x^2 = 1`, and `-3/4 ≤ x i ≤ 1/2` for all `i ∈ V`,
then the skew quartic `P_{3/2}` with `λ = 3/2` yields the full MMS bound `(n - 1).choose (k - 1)`. -/
theorem mms_of_bounded_entries {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hn : 200 * k ≤ V.card) (x : α → ℝ)
    (hzero : ∑ i ∈ V, x i = 0) (hsq : ∑ i ∈ V, (x i) ^ 2 = 1)
    (hlo : ∀ i ∈ V, -(3 / 4 : ℝ) ≤ x i) (hhi : ∀ i ∈ V, x i ≤ (1 / 2 : ℝ)) :
    (V.card - 1).choose (k - 1) ≤ nonnegSubsetCountOn V k x := by
  classical
  set n := V.card
  set Ω := V.powersetCard k
  have hkn : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hΩ_card : Ω.card = n.choose k := Finset.card_powersetCard k V
  have hΩ_ne : Ω.Nonempty := Finset.card_pos.mp (hΩ_card ▸ Nat.choose_pos hkn)
  have hΩ_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hn_r : (200 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmean : ∑ S ∈ Ω, ∑ i ∈ S, x i = 0 := by
    have h1 := subsetSum_moment_1 V k hn1 hkn x
    rw [hzero, mul_zero, div_eq_zero_iff] at h1
    exact h1.resolve_right hΩ_pos.ne'
  -- Apply skew_quartic_32_bound with λ = 3/2
  have hskew := skew_quartic_32_bound Ω hΩ_ne (fun S => ∑ i ∈ S, x i) hmean (3 / 2) (by norm_num)
  rw [hΩ_card] at hskew
  -- Substitute exact moments E2, E3, E4
  set m2 : ℝ := (k : ℝ) * ((n : ℝ) - k) / ((n : ℝ) * ((n : ℝ) - 1))
  set c3 : ℝ := (k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - 2 * k) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
  set c4 : ℝ := (k : ℝ) * ((n : ℝ) - k) *
      ((n : ℝ) ^ 2 + (n : ℝ) - 6 * (k : ℝ) * (n : ℝ) + 6 * (k : ℝ) ^ 2) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
  set c22 : ℝ := 3 * (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
  have hE2 : (∑ S ∈ Ω, (∑ i ∈ S, x i) ^ 2) / (n.choose k : ℝ) = m2 := by
    have h := subsetSum_moment_2_zero_sum V k hn2 hkn x hzero
    rw [hsq, mul_one] at h; exact h
  have hE3 : (∑ S ∈ Ω, (∑ i ∈ S, x i) ^ 3) / (n.choose k : ℝ) = c3 * (∑ i ∈ V, (x i) ^ 3) :=
    subsetSum_moment_3_zero_sum V k hn3 hkn x hzero
  have hE4 : (∑ S ∈ Ω, (∑ i ∈ S, x i) ^ 4) / (n.choose k : ℝ) =
      c4 * (∑ i ∈ V, (x i) ^ 4) + c22 := by
    have h := subsetSum_moment_4_zero_sum V k hn4 hkn x hzero
    rw [hsq, one_pow, mul_one] at h; exact h
  have hbounds := skew_coeff_bounds (n : ℝ) (k : ℝ) hk_r hn_r
  obtain ⟨hc4_pos, hr_lo, hr_hi, hm2_ge, hc4_le, hc22_le⟩ := hbounds
  set r : ℝ := c3 / (3 * c4)
  -- Pointwise bound: x^2 + r*x ≤ 1/4 + r/2 ≤ 9/20, hence S4 + r*S3 ≤ 9/20
  have hS43 : (∑ i ∈ V, (x i) ^ 4) + r * (∑ i ∈ V, (x i) ^ 3) ≤ (9 / 20 : ℝ) := by
    have hsum_eq : (∑ i ∈ V, (x i) ^ 4) + r * (∑ i ∈ V, (x i) ^ 3) =
        ∑ i ∈ V, (x i) ^ 2 * ((x i) ^ 2 + r * x i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum_eq]
    calc ∑ i ∈ V, (x i) ^ 2 * ((x i) ^ 2 + r * x i)
        ≤ ∑ i ∈ V, (x i) ^ 2 * (9 / 20 : ℝ) := by
          apply Finset.sum_le_sum; intro i hi
          have hlo_i := hlo i hi
          have hhi_i := hhi i hi
          have hpt : (x i) ^ 2 + r * x i ≤ (9 / 20 : ℝ) := by
            have h1 : (1 / 4 : ℝ) + r / 2 - ((x i) ^ 2 + r * x i) =
                ((1 / 2 : ℝ) - x i) * (x i + (1 / 2 : ℝ) + r) := by ring
            have h2 : 0 ≤ ((1 / 2 : ℝ) - x i) * (x i + (1 / 2 : ℝ) + r) :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          exact mul_le_mul_of_nonneg_left hpt (sq_nonneg _)
      _ = (9 / 20 : ℝ) := by rw [← Finset.sum_mul, hsq, one_mul]
  -- Combine into P(X ≥ 0) ≥ k / n
  have hc3_eq : c3 = 3 * c4 * r := by
    rw [show r = c3 / (3 * c4) from rfl, mul_div_cancel₀ _ (by positivity)]
  have hlhs_ge : 2 * ((k : ℝ) / (n : ℝ)) ≤
      2 * (3 / 2 : ℝ) ^ 2 * ((∑ S ∈ Ω, (∑ i ∈ S, x i) ^ 2) / (n.choose k : ℝ)) -
      (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 * ((∑ S ∈ Ω, (∑ i ∈ S, x i) ^ 3) / (n.choose k : ℝ)) -
      (3 / 2 : ℝ) ^ 4 * ((∑ S ∈ Ω, (∑ i ∈ S, x i) ^ 4) / (n.choose k : ℝ)) := by
    rw [hE2, hE3, hE4]
    exact skew_arith_helper ((k : ℝ) / (n : ℝ)) m2 c3 c4 c22
      (∑ i ∈ V, (x i) ^ 3) (∑ i ∈ V, (x i) ^ 4) r (div_pos hk_pos hn_pos) hc4_pos hc3_eq
      hS43 hm2_ge hc4_le hc22_le
  have hprob : (k : ℝ) / (n : ℝ) ≤
      ((Ω.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) / (n.choose k : ℝ) := by
    dsimp only at hskew
    linarith only [hlhs_ge, hskew]
  rw [le_div_iff₀ hΩ_pos] at hprob
  have hch_id : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    have hnat : k * n.choose k = n * (n - 1).choose (k - 1) := by
      have hn' : (n - 1) + 1 = n := by omega
      have hk' : (k - 1) + 1 = k := by omega
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [hn', hk'] at h
      linarith [mul_comm k (n.choose k)]
    exact_mod_cast hnat
  have hmul : ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
    field_simp [hn_pos.ne']; linarith only [hch_id]
  have hge_r : ((n - 1).choose (k - 1) : ℝ) ≤ (nonnegSubsetCountOn V k x : ℝ) := by
    rw [nonnegSubsetCountOn_eq_card_filter]; linarith only [hprob, hmul]
  exact_mod_cast hge_r

/-! ### Combined Outlier Reduction: either MMS holds or there is a heavy positive vertex -/

/-- For `k ≥ 2`, `200 * k ≤ |V|`, and zero-sum `x : α → ℝ` on `V`, either the full MMS bound
holds immediately, or there exist `i₀ ∈ V` and a positively rescaled weight vector `y` with
`nonnegSubsetCountOn V k y = nonnegSubsetCountOn V k x`, `y i₀ = 1`,
`∑_{i ∈ V \ {i₀}} y i = -1`, and `∑_{i ∈ V \ {i₀}} (y i)^2 ≤ 3`. -/
theorem heavy_positive_or_mms {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hn : 200 * k ≤ V.card) (x : α → ℝ) (hzero : ∑ i ∈ V, x i = 0) :
    (V.card - 1).choose (k - 1) ≤ nonnegSubsetCountOn V k x ∨
    ∃ i₀ ∈ V, ∃ y : α → ℝ,
      nonnegSubsetCountOn V k y = nonnegSubsetCountOn V k x ∧
      y i₀ = 1 ∧
      ∑ i ∈ V.erase i₀, y i = -1 ∧
      ∑ i ∈ V.erase i₀, (y i) ^ 2 ≤ 3 := by
  set S2 : ℝ := ∑ i ∈ V, (x i) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases hS2_zero : S2 = 0
  · left
    rw [nonnegSubsetCountOn_of_zero_sq V k x hS2_zero]
    have hn1 : V.card = (V.card - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hn1, hk1, Nat.choose_succ_succ]
    omega
  · have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2_zero)
    set s : ℝ := Real.sqrt S2
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hS2_pos
    have hs_sq : s ^ 2 = S2 := Real.sq_sqrt hS2_nn
    set u : α → ℝ := fun i => s⁻¹ * x i
    have hu_count : nonnegSubsetCountOn V k u = nonnegSubsetCountOn V k x :=
      nonnegSubsetCountOn_scale V k x s⁻¹ (inv_pos.mpr hs_pos)
    have hu_zero : ∑ i ∈ V, u i = 0 := by
      simp only [u, ← Finset.mul_sum, hzero, mul_zero]
    have hu_sq : ∑ i ∈ V, (u i) ^ 2 = 1 := by
      have h1 : ∑ i ∈ V, (u i) ^ 2 = (s ^ 2)⁻¹ * S2 := by
        simp only [u, S2, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, hs_sq, inv_mul_cancel₀ hS2_pos.ne']
    by_cases hneg : ∃ i₀ ∈ V, u i₀ ≤ -(3 / 4 : ℝ)
    · left
      obtain ⟨i₀, hi₀, hle⟩ := hneg
      rw [← hu_count]
      exact mms_of_large_neg V k hk hn u hu_zero hu_sq i₀ hi₀ hle
    · push Not at hneg
      by_cases hpos : ∃ i₀ ∈ V, (1 / 2 : ℝ) < u i₀
      · right
        obtain ⟨i₀, hi₀, hgt⟩ := hpos
        have hui_pos : 0 < u i₀ := by linarith
        set y : α → ℝ := fun i => (u i₀)⁻¹ * u i
        refine ⟨i₀, hi₀, y, ?_, ?_, ?_, ?_⟩
        · rw [nonnegSubsetCountOn_scale V k u (u i₀)⁻¹ (inv_pos.mpr hui_pos), hu_count]
        · simp only [y, inv_mul_cancel₀ hui_pos.ne']
        · have hy_zero : ∑ i ∈ V, y i = 0 := by
            simp only [y, ← Finset.mul_sum, hu_zero, mul_zero]
          have hadd : y i₀ + ∑ i ∈ V.erase i₀, y i = ∑ i ∈ V, y i :=
            Finset.add_sum_erase V y hi₀
          have hyi : y i₀ = 1 := by simp only [y, inv_mul_cancel₀ hui_pos.ne']
          linarith
        · have hy_sq : ∑ i ∈ V, (y i) ^ 2 = ((u i₀) ^ 2)⁻¹ := by
            have h1 : ∑ i ∈ V, (y i) ^ 2 = ((u i₀) ^ 2)⁻¹ * ∑ i ∈ V, (u i) ^ 2 := by
              simp only [y, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _; ring
            rw [h1, hu_sq, mul_one]
          have hadd : (y i₀) ^ 2 + ∑ i ∈ V.erase i₀, (y i) ^ 2 = ∑ i ∈ V, (y i) ^ 2 :=
            Finset.add_sum_erase V (fun i => (y i) ^ 2) hi₀
          have hyi : y i₀ = 1 := by simp only [y, inv_mul_cancel₀ hui_pos.ne']
          have hinv : ((u i₀) ^ 2)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            nlinarith
          rw [hyi, one_pow] at hadd
          linarith
      · left
        push Not at hpos
        rw [← hu_count]
        exact mms_of_bounded_entries V k hk hn u hu_zero hu_sq
          (fun i hi => (hneg i hi).le) hpos

end MMSLinear
