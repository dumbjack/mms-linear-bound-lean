module

public import Mathlib

/-!
# Cantelli's Inequality, Sampling-Without-Replacement Moments, Quartic SOS, and Weak MMS

This module establishes:
1. Cantelli's one-sided inequality on finite uniform spaces (`cantelli_neg_bound`, `cantelli_nonneg`).
2. Exact sampling-without-replacement moments up to order 4 on `V.powersetCard k`
   (`subsetSum_moment_1`, `subsetSum_variance_le`, `subsetSum_moment_2_zero_sum`,
   `subsetSum_moment_3_zero_sum`, `subsetSum_moment_4_zero_sum`).
3. Elementary rational quartic sum-of-squares indicator bounds (`quartic_indicator_P2`,
   `quartic_indicator_P32`, `quartic_nonneg_bound`, `skew_quartic_32_bound`).
4. The universal Weak MMS bound (`weak_mms_finset`): for all `k ≥ 2` and `m ≥ 6 * k`,
   `nonnegSubsetCountOn V k w ≥ (9 / 20) * (m - 1).choose (k - 1)`.
-/

@[expose] public section

open Finset

namespace MMSLinear

/-! ### Nonnegative k-subset count on an arbitrary Finset -/

/-- Number of `k`-element subsets of `V` whose sum of weights `x` is nonnegative. -/
noncomputable def nonnegSubsetCountOn {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (x : α → ℝ) : ℕ :=
  letI := Classical.decPred (fun S : Finset α => 0 ≤ ∑ i ∈ S, x i)
  ((V.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card

lemma nonnegSubsetCountOn_eq_card_filter {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (x : α → ℝ) [DecidablePred (fun S : Finset α => 0 ≤ ∑ i ∈ S, x i)] :
    nonnegSubsetCountOn V k x =
      ((V.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card := by
  unfold nonnegSubsetCountOn
  congr 1
  ext S
  simp

lemma nonnegSubsetCountOn_shift_le {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (x : α → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    nonnegSubsetCountOn V k (fun i => x i - c) ≤ nonnegSubsetCountOn V k x := by
  classical
  simp only [nonnegSubsetCountOn_eq_card_filter]
  apply Finset.card_le_card
  intro S hS
  rw [Finset.mem_filter] at hS ⊢
  refine ⟨hS.1, ?_⟩
  have hsum : ∑ i ∈ S, (x i - c) = (∑ i ∈ S, x i) - (S.card : ℝ) * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ (S.card : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
  linarith [hS.2]

lemma nonnegSubsetCountOn_scale {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (x : α → ℝ) (c : ℝ) (hc : 0 < c) :
    nonnegSubsetCountOn V k (fun i => c * x i) = nonnegSubsetCountOn V k x := by
  classical
  simp only [nonnegSubsetCountOn_eq_card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, ← Finset.mul_sum]
  constructor
  · rintro ⟨hS, hmul⟩
    exact ⟨hS, nonneg_of_mul_nonneg_right hmul hc⟩
  · rintro ⟨hS, hsum⟩
    exact ⟨hS, mul_nonneg hc.le hsum⟩

lemma nonnegSubsetCountOn_of_zero_sq {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (x : α → ℝ) (hsq : ∑ i ∈ V, (x i) ^ 2 = 0) :
    nonnegSubsetCountOn V k x = V.card.choose k := by
  classical
  have hx0 : ∀ i ∈ V, x i = 0 := by
    intro i hi
    have hle : (x i) ^ 2 ≤ ∑ j ∈ V, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) hi
    have hsq0 : (x i) ^ 2 = 0 := le_antisymm (hsq ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  rw [nonnegSubsetCountOn_eq_card_filter]
  have hfilt : (V.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) = V.powersetCard k := by
    rw [Finset.filter_eq_self]
    intro S hS
    have hsub : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
    have hsum0 : ∑ i ∈ S, x i = 0 := Finset.sum_eq_zero (fun i hi => hx0 i (hsub hi))
    linarith
  rw [hfilt, Finset.card_powersetCard]

/-! ### Cantelli's one-sided inequality on finite uniform spaces -/

/-- Cantelli's one-sided tail inequality on a finite nonempty set `Ω`. -/
theorem cantelli_neg_bound {β : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (Z : β → ℝ) (t : ℝ) (ht : 0 < t) :
    let N : ℝ := Ω.card
    let μ : ℝ := (∑ ω ∈ Ω, Z ω) / N
    let v : ℝ := (∑ ω ∈ Ω, (Z ω - μ) ^ 2) / N
    letI := Classical.decPred (fun ω : β => Z ω - μ ≤ -t)
    ((Ω.filter (fun ω => Z ω - μ ≤ -t)).card : ℝ) / N ≤ v / (v + t ^ 2) := by
  classical
  intro N μ v
  have hN : 0 < N := Nat.cast_pos.mpr hΩ.card_pos
  have hv : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun ω _ => sq_nonneg _)) hN.le
  have hden : 0 < v + t ^ 2 := by positivity
  have hsum_zero : ∑ ω ∈ Ω, (Z ω - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [μ, N]
    field_simp [hN.ne']
    ring
  have hsum_sq : ∑ ω ∈ Ω, (Z ω - μ) ^ 2 = N * v := by
    simp only [v]
    field_simp [hN.ne']
  have hquad_sum : ∑ ω ∈ Ω, (v - t * (Z ω - μ)) ^ 2 = N * v * (v + t ^ 2) := by
    have hexp : ∀ ω ∈ Ω, (v - t * (Z ω - μ)) ^ 2 =
        v ^ 2 - 2 * v * t * (Z ω - μ) + t ^ 2 * (Z ω - μ) ^ 2 := fun ω _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_zero, hsum_sq]
    ring
  have hfilt_le : ((Ω.filter (fun ω => Z ω - μ ≤ -t)).card : ℝ) * (v + t ^ 2) ^ 2 ≤
      ∑ ω ∈ Ω, (v - t * (Z ω - μ)) ^ 2 := by
    calc ((Ω.filter (fun ω => Z ω - μ ≤ -t)).card : ℝ) * (v + t ^ 2) ^ 2
        = ∑ _ω ∈ Ω.filter (fun ω => Z ω - μ ≤ -t), (v + t ^ 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Ω.filter (fun ω => Z ω - μ ≤ -t), (v - t * (Z ω - μ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro ω hω
            have hle : Z ω - μ ≤ -t := (Finset.mem_filter.mp hω).2
            have h1 : v + t ^ 2 ≤ v - t * (Z ω - μ) := by nlinarith
            nlinarith
      _ ≤ ∑ ω ∈ Ω, (v - t * (Z ω - μ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
  rw [hquad_sum] at hfilt_le
  rw [div_le_div_iff₀ hN hden]
  nlinarith

/-- Cantelli's one-sided lower bound on `P(Z ≥ 0)` when `E[Z] > 0`. -/
theorem cantelli_nonneg {β : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (Z : β → ℝ)
    (hμ : 0 < (∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)) :
    let N : ℝ := Ω.card
    let μ : ℝ := (∑ ω ∈ Ω, Z ω) / N
    let v : ℝ := (∑ ω ∈ Ω, (Z ω - μ) ^ 2) / N
    letI := Classical.decPred (fun ω : β => 0 ≤ Z ω)
    μ ^ 2 / (μ ^ 2 + v) ≤ ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) / N := by
  classical
  intro N μ v
  have hN : 0 < N := Nat.cast_pos.mpr hΩ.card_pos
  have hv : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun ω _ => sq_nonneg _)) hN.le
  have hneg := cantelli_neg_bound Ω hΩ Z μ hμ
  have hpart : (Ω.filter (fun ω => 0 ≤ Z ω)).card + (Ω.filter (fun ω => ¬ (0 ≤ Z ω))).card =
      Ω.card := Finset.card_filter_add_card_filter_not _
  have hsub : (Ω.filter (fun ω => ¬ (0 ≤ Z ω))).card ≤
      (Ω.filter (fun ω => Z ω - μ ≤ -μ)).card := by
    apply Finset.card_le_card
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, by linarith⟩
  have h1 : ((Ω.filter (fun ω => ¬ (0 ≤ Z ω))).card : ℝ) / N ≤ v / (v + μ ^ 2) := by
    calc ((Ω.filter (fun ω => ¬ (0 ≤ Z ω))).card : ℝ) / N
        ≤ ((Ω.filter (fun ω => Z ω - μ ≤ -μ)).card : ℝ) / N :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hN.le
      _ ≤ v / (v + μ ^ 2) := hneg
  have hsum : ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) / N +
      ((Ω.filter (fun ω => ¬ (0 ≤ Z ω))).card : ℝ) / N = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart]
    exact div_self hN.ne'
  have hden : 0 < μ ^ 2 + v := by positivity
  have hcompl : 1 - v / (v + μ ^ 2) = μ ^ 2 / (μ ^ 2 + v) := by
    field_simp [hden.ne', (show v + μ ^ 2 ≠ 0 by linarith)]
    ring
  linarith

/-! ### Elementary rational quartic SOS indicator bounds -/

/-- Symmetric quartic SOS indicator bound: `2t + 3t^2 - t^4 ≤ 5 * 1_{t ≥ 0}`. -/
lemma quartic_indicator_P2 (t : ℝ) :
    2 * t + 3 * t ^ 2 - t ^ 4 ≤ if 0 ≤ t then (5 : ℝ) else 0 := by
  split_ifs with ht
  · nlinarith [sq_nonneg (t ^ 2 - 2), sq_nonneg (t - 1)]
  · push Not at ht
    have hfac : 2 * t + 3 * t ^ 2 - t ^ 4 = t * (2 - t) * (t + 1) ^ 2 := by ring
    rw [hfac]
    have h1 : t * (2 - t) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)

/-- Skew quartic SOS indicator bound: `(3/2)t + 2t^2 - (1/2)t^3 - t^4 ≤ 2 * 1_{t ≥ 0}`. -/
lemma quartic_indicator_P32 (t : ℝ) :
    (3 / 2 : ℝ) * t + 2 * t ^ 2 - (1 / 2 : ℝ) * t ^ 3 - t ^ 4 ≤ if 0 ≤ t then (2 : ℝ) else 0 := by
  split_ifs with ht
  · have hid : (2 : ℝ) - ((3 / 2 : ℝ) * t + 2 * t ^ 2 - (1 / 2 : ℝ) * t ^ 3 - t ^ 4) =
        (t - 1) ^ 2 * ((t + 5 / 4) ^ 2 + 7 / 16) := by ring
    have hnn : 0 ≤ (t - 1) ^ 2 * ((t + 5 / 4) ^ 2 + 7 / 16) := by positivity
    linarith
  · push Not at ht
    have hfac : (3 / 2 : ℝ) * t + 2 * t ^ 2 - (1 / 2 : ℝ) * t ^ 3 - t ^ 4 =
        t * (3 / 2 - t) * (t + 1) ^ 2 := by ring
    rw [hfac]
    have h1 : t * (3 / 2 - t) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)

/-- Zero-mean symmetric quartic positivity bound: `P(Z ≥ 0) ≥ (9/20) * (E[Z^2])^2 / E[Z^4]`. -/
theorem quartic_nonneg_bound {β : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (Z : β → ℝ) (hmean : ∑ ω ∈ Ω, Z ω = 0) (hsq_pos : 0 < ∑ ω ∈ Ω, (Z ω) ^ 2) :
    let N : ℝ := Ω.card
    let E2 : ℝ := (∑ ω ∈ Ω, (Z ω) ^ 2) / N
    let E4 : ℝ := (∑ ω ∈ Ω, (Z ω) ^ 4) / N
    letI := Classical.decPred (fun ω : β => 0 ≤ Z ω)
    0 < E4 ∧ (9 / 20 : ℝ) * E2 ^ 2 / E4 ≤ ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) / N := by
  classical
  intro N E2 E4
  have hN : 0 < N := Nat.cast_pos.mpr hΩ.card_pos
  have hE2_pos : 0 < E2 := div_pos hsq_pos hN
  have hE4_pos : 0 < E4 := by
    have hex : ∃ ω ∈ Ω, Z ω ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ ω ∈ Ω, (Z ω) ^ 2 = 0 := Finset.sum_eq_zero (fun ω hω => by simp [h ω hω])
      linarith
    obtain ⟨ω0, hω0, hne⟩ := hex
    have hpos4 : 0 < ∑ ω ∈ Ω, (Z ω) ^ 4 := by
      calc (0 : ℝ) < (Z ω0) ^ 4 := by positivity
        _ ≤ ∑ ω ∈ Ω, (Z ω) ^ 4 :=
          Finset.single_le_sum (f := fun ω => (Z ω) ^ 4) (fun ω _ => by positivity) hω0
    exact div_pos hpos4 hN
  refine ⟨hE4_pos, ?_⟩
  set lam : ℝ := Real.sqrt (3 * E2 / (2 * E4))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 3 * E2 / (2 * E4) := Real.sq_sqrt (by positivity)
  have hsum_le : ∑ ω ∈ Ω, (2 * (lam * Z ω) + 3 * (lam * Z ω) ^ 2 - (lam * Z ω) ^ 4) ≤
      ∑ ω ∈ Ω, (if 0 ≤ lam * Z ω then (5 : ℝ) else 0) :=
    Finset.sum_le_sum (fun ω _ => quartic_indicator_P2 (lam * Z ω))
  have hrhs : ∑ ω ∈ Ω, (if 0 ≤ lam * Z ω then (5 : ℝ) else 0) =
      5 * ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) := by
    have heq : ∀ ω ∈ Ω, (if 0 ≤ lam * Z ω then (5 : ℝ) else 0) =
        (if 0 ≤ Z ω then (5 : ℝ) else 0) := by
      intro ω _
      have hiff : 0 ≤ lam * Z ω ↔ 0 ≤ Z ω :=
        ⟨fun h => nonneg_of_mul_nonneg_right h hlam_pos, fun h => mul_nonneg hlam_pos.le h⟩
      simp [hiff]
    rw [Finset.sum_congr rfl heq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero]
    ring
  have hlhs : ∑ ω ∈ Ω, (2 * (lam * Z ω) + 3 * (lam * Z ω) ^ 2 - (lam * Z ω) ^ 4) =
      N * (3 * lam ^ 2 * E2 - lam ^ 4 * E4) := by
    have h1 : ∀ ω ∈ Ω, 2 * (lam * Z ω) + 3 * (lam * Z ω) ^ 2 - (lam * Z ω) ^ 4 =
        (2 * lam) * Z ω + (3 * lam ^ 2) * (Z ω) ^ 2 - lam ^ 4 * (Z ω) ^ 4 := fun ω _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmean]
    have h2 : ∑ ω ∈ Ω, (Z ω) ^ 2 = N * E2 := by simp only [E2]; field_simp [hN.ne']
    have h4 : ∑ ω ∈ Ω, (Z ω) ^ 4 = N * E4 := by simp only [E4]; field_simp [hN.ne']
    rw [h2, h4]; ring
  rw [hlhs, hrhs] at hsum_le
  have hval : 3 * lam ^ 2 * E2 - lam ^ 4 * E4 = 9 / 4 * E2 ^ 2 / E4 := by
    have hlam4 : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    rw [hlam4, hlam_sq]
    field_simp [hE4_pos.ne']
    ring
  rw [hval] at hsum_le
  rw [le_div_iff₀ hN]
  have h9 : (9 / 20 : ℝ) * E2 ^ 2 / E4 * N = N * (9 / 4 * E2 ^ 2 / E4) / 5 := by ring
  linarith

/-- Zero-mean skew quartic bound for `a = 3/2, M = 2`:
`2 * lam^2 * E2 - (1/2) * lam^3 * E3 - lam^4 * E4 ≤ 2 * P(Z ≥ 0)`. -/
theorem skew_quartic_32_bound {β : Type*} [DecidableEq β] (Ω : Finset β) (hΩ : Ω.Nonempty)
    (Z : β → ℝ) (hmean : ∑ ω ∈ Ω, Z ω = 0) (lam : ℝ) (hlam : 0 < lam) :
    let N : ℝ := Ω.card
    let E2 : ℝ := (∑ ω ∈ Ω, (Z ω) ^ 2) / N
    let E3 : ℝ := (∑ ω ∈ Ω, (Z ω) ^ 3) / N
    let E4 : ℝ := (∑ ω ∈ Ω, (Z ω) ^ 4) / N
    letI := Classical.decPred (fun ω : β => 0 ≤ Z ω)
    2 * lam ^ 2 * E2 - (1 / 2 : ℝ) * lam ^ 3 * E3 - lam ^ 4 * E4 ≤
      2 * (((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) / N) := by
  classical
  intro N E2 E3 E4
  have hN : 0 < N := Nat.cast_pos.mpr hΩ.card_pos
  have hsum_le : ∑ ω ∈ Ω, ((3 / 2 : ℝ) * (lam * Z ω) + 2 * (lam * Z ω) ^ 2 -
      (1 / 2 : ℝ) * (lam * Z ω) ^ 3 - (lam * Z ω) ^ 4) ≤
      ∑ ω ∈ Ω, (if 0 ≤ lam * Z ω then (2 : ℝ) else 0) :=
    Finset.sum_le_sum (fun ω _ => quartic_indicator_P32 (lam * Z ω))
  have hrhs : ∑ ω ∈ Ω, (if 0 ≤ lam * Z ω then (2 : ℝ) else 0) =
      2 * ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) := by
    have heq : ∀ ω ∈ Ω, (if 0 ≤ lam * Z ω then (2 : ℝ) else 0) =
        (if 0 ≤ Z ω then (2 : ℝ) else 0) := by
      intro ω _
      have hiff : 0 ≤ lam * Z ω ↔ 0 ≤ Z ω :=
        ⟨fun h => nonneg_of_mul_nonneg_right h hlam, fun h => mul_nonneg hlam.le h⟩
      simp [hiff]
    rw [Finset.sum_congr rfl heq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero]
    ring
  have hlhs : ∑ ω ∈ Ω, ((3 / 2 : ℝ) * (lam * Z ω) + 2 * (lam * Z ω) ^ 2 -
      (1 / 2 : ℝ) * (lam * Z ω) ^ 3 - (lam * Z ω) ^ 4) =
      N * (2 * lam ^ 2 * E2 - (1 / 2 : ℝ) * lam ^ 3 * E3 - lam ^ 4 * E4) := by
    have h1 : ∀ ω ∈ Ω, (3 / 2 : ℝ) * (lam * Z ω) + 2 * (lam * Z ω) ^ 2 -
        (1 / 2 : ℝ) * (lam * Z ω) ^ 3 - (lam * Z ω) ^ 4 =
        ((3 / 2 : ℝ) * lam) * Z ω + (2 * lam ^ 2) * (Z ω) ^ 2 -
        ((1 / 2 : ℝ) * lam ^ 3) * (Z ω) ^ 3 - lam ^ 4 * (Z ω) ^ 4 := fun ω _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hmean]
    have h2 : ∑ ω ∈ Ω, (Z ω) ^ 2 = N * E2 := by simp only [E2]; field_simp [hN.ne']
    have h3 : ∑ ω ∈ Ω, (Z ω) ^ 3 = N * E3 := by simp only [E3]; field_simp [hN.ne']
    have h4 : ∑ ω ∈ Ω, (Z ω) ^ 4 = N * E4 := by simp only [E4]; field_simp [hN.ne']
    rw [h2, h3, h4]; ring
  rw [hlhs, hrhs] at hsum_le
  have hdiv : 2 * lam ^ 2 * E2 - (1 / 2 : ℝ) * lam ^ 3 * E3 - lam ^ 4 * E4 ≤
      (2 * ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ)) / N :=
    (le_div_iff₀ hN).mpr (by linarith)
  have hrew : (2 * ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ)) / N =
      2 * (((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) / N) := by ring
  linarith

/-! ### Exact inclusion counts and sampling-without-replacement moments -/

/-- Number of `k`-element subsets of `V` containing a fixed subset `T ⊆ V`. -/
lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    (V T : Finset α) (k : ℕ) (hTV : T ⊆ V) (hTk : T.card ≤ k) :
    ((V.powersetCard k).filter (fun S => T ⊆ S)).card = (V.card - T.card).choose (k - T.card) := by
  have hbij : ((V.powersetCard k).filter (fun S => T ⊆ S)).card =
      ((V \ T).powersetCard (k - T.card)).card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hS.1.1 (Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      have hdisj : Disjoint R T :=
        Finset.disjoint_left.mpr (fun a haR haT => (Finset.mem_sdiff.mp (hR.1 haR)).2 haT)
      refine ⟨R ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) hTV, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hR.2, Nat.sub_add_cancel hTk]
      · rw [Finset.union_sdiff_cancel_right hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTV]

/-- Inclusion count when `T.card > k` is `0`. -/
lemma card_powersetCard_filter_subset_of_gt {α : Type*} [DecidableEq α]
    (V T : Finset α) (k : ℕ) (hgt : k < T.card) :
    ((V.powersetCard k).filter (fun S => T ⊆ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hTS
  have hle : T.card ≤ S.card := Finset.card_le_card hTS
  rw [(Finset.mem_powersetCard.mp hS).2] at hle
  omega

/-- Ratio `(n - r).choose (k - r) / n.choose k` as a falling-factorial ratio in `ℝ`. -/
lemma choose_sub_div_choose {n k r : ℕ} (hkn : k ≤ n) (hrn : r ≤ n) :
    (if r ≤ k then ((n - r).choose (k - r) : ℝ) else 0) / (n.choose k : ℝ) =
      (Nat.descFactorial k r : ℝ) / (Nat.descFactorial n r : ℝ) := by
  have hnc_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hdesc_n_pos : (0 : ℝ) < (Nat.descFactorial n r : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrn)
  split_ifs with hrk
  · rw [div_eq_div_iff hnc_pos.ne' hdesc_n_pos.ne']
    norm_cast
    -- Use n.choose k * k.descFactorial r = n.descFactorial r * (n - r).choose (k - r)
    -- Proof by induction on r:
    clear hnc_pos hdesc_n_pos
    induction r with
    | zero => simp
    | succ r ih =>
      have hrk' : r ≤ k := Nat.le_of_succ_le hrk
      have hrn' : r ≤ n := Nat.le_of_succ_le hrn
      have h1 := ih hrn' hrk'
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      -- Need: (n - (r + 1)).choose (k - (r + 1)) * ((n - r) * n.descFactorial r) =
      --       (k - r) * k.descFactorial r * n.choose k
      have hch : (k - r) * (n - r).choose (k - r) = (n - r) * (n - (r + 1)).choose (k - (r + 1)) := by
        have hkr_pos : 1 ≤ k - r := by omega
        have hnr_pos : 1 ≤ n - r := by omega
        have hsub1 : n - r - 1 = n - (r + 1) := by omega
        have hsub2 : k - r - 1 = k - (r + 1) := by omega
        have := Nat.add_one_mul_choose_eq (n - (r + 1)) (k - (r + 1))
        have hnr_eq : n - (r + 1) + 1 = n - r := by omega
        have hkr_eq : k - (r + 1) + 1 = k - r := by omega
        rw [hnr_eq, hkr_eq] at this
        linarith
      calc (n - (r + 1)).choose (k - (r + 1)) * ((n - r) * n.descFactorial r)
          = ((n - r) * (n - (r + 1)).choose (k - (r + 1))) * n.descFactorial r := by ring
        _ = ((k - r) * (n - r).choose (k - r)) * n.descFactorial r := by rw [hch]
        _ = (k - r) * ((n - r).choose (k - r) * n.descFactorial r) := by ring
        _ = (k - r) * (k.descFactorial r * n.choose k) := by rw [h1]
        _ = (k - r) * k.descFactorial r * n.choose k := by ring
  · push Not at hrk
    rw [zero_div, Nat.descFactorial_eq_zero_iff_lt.mpr hrk]
    simp

/-- Inclusion probability for a fixed subset `T ⊆ V` of size `r` in a uniform `k`-subset of `V`. -/
lemma inclusion_prob {α : Type*} [DecidableEq α] (V T : Finset α) (k : ℕ)
    (hTV : T ⊆ V) (hkn : k ≤ V.card) :
    (((V.powersetCard k).filter (fun S => T ⊆ S)).card : ℝ) / (V.card.choose k : ℝ) =
      (Nat.descFactorial k T.card : ℝ) / (Nat.descFactorial V.card T.card : ℝ) := by
  have hrn : T.card ≤ V.card := Finset.card_le_card hTV
  rw [← choose_sub_div_choose hkn hrn]
  split_ifs with hTk
  · rw [card_powersetCard_filter_subset V T k hTV hTk]
  · push Not at hTk
    rw [card_powersetCard_filter_subset_of_gt V T k hTk, Nat.cast_zero]

/-- Exact 1st moment of `X = ∑ i ∈ S, x i` for `S ∼ Unif(V.powersetCard k)`. -/
theorem subsetSum_moment_1 {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (_hn : 1 ≤ V.card) (hkn : k ≤ V.card) (x : α → ℝ) :
    (∑ S ∈ V.powersetCard k, ∑ i ∈ S, x i) / (V.card.choose k : ℝ) =
      ((k : ℝ) / (V.card : ℝ)) * (∑ i ∈ V, x i) := by
  have hswap : ∑ S ∈ V.powersetCard k, ∑ i ∈ S, x i =
      ∑ i ∈ V, (((V.powersetCard k).filter (fun S => {i} ⊆ S)).card : ℝ) * x i := by
    calc ∑ S ∈ V.powersetCard k, ∑ i ∈ S, x i
        = ∑ S ∈ V.powersetCard k, ∑ i ∈ V, if i ∈ S then x i else 0 := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
      _ = ∑ i ∈ V, ∑ S ∈ V.powersetCard k, if i ∈ S then x i else 0 := Finset.sum_comm
      _ = ∑ i ∈ V, (((V.powersetCard k).filter (fun S => {i} ⊆ S)).card : ℝ) * x i := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [Finset.singleton_subset_iff, Finset.sum_ite, Finset.sum_const,
              nsmul_eq_mul, mul_zero, add_zero]
  rw [hswap, Finset.sum_div]
  have hterm : ∀ i ∈ V,
      (((V.powersetCard k).filter (fun S => {i} ⊆ S)).card : ℝ) * x i / (V.card.choose k : ℝ) =
        ((k : ℝ) / (V.card : ℝ)) * x i := by
    intro i hi
    rw [mul_div_right_comm, inclusion_prob V {i} k (Finset.singleton_subset_iff.mpr hi) hkn]
    simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- Exact 2nd moment under zero-sum: `E[X^2] = m2(n, k) * S2`. -/
theorem subsetSum_moment_2_zero_sum {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hn : 2 ≤ V.card) (hkn : k ≤ V.card) (x : α → ℝ) (hzero : ∑ i ∈ V, x i = 0) :
    (∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 2) / (V.card.choose k : ℝ) =
      ((k : ℝ) * ((V.card : ℝ) - k) / ((V.card : ℝ) * ((V.card : ℝ) - 1))) *
        (∑ i ∈ V, (x i) ^ 2) := by
  set n := V.card
  set p1 : ℝ := (k : ℝ) / (n : ℝ)
  set p2 : ℝ := ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprob1 : ∀ i ∈ V,
      (((V.powersetCard k).filter (fun S => {i} ⊆ S)).card : ℝ) / (n.choose k : ℝ) = p1 := by
    intro i hi
    rw [inclusion_prob V {i} k (Finset.singleton_subset_iff.mpr hi) hkn]
    simp [p1, n]
  have hprob2 : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) /
        (n.choose k : ℝ) = p2 := by
    intro i hi j hj hij
    have hsub : ({i, j} : Finset α) ⊆ V := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    rw [inclusion_prob V {i, j} k hsub hkn, Finset.card_pair hij]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul, mul_one,
      p2, n]
    rcases k with _ | k'
    · simp
    · have h1 : ((V.card - 1 : ℕ) : ℝ) = (V.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ V.card)]; norm_num
      have h2 : ((k' + 1 - 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [h1, h2]; ring
  have hexp : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 2 =
      ∑ i ∈ V, ∑ j ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j) := by
    calc ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 2
        = ∑ S ∈ V.powersetCard k, ∑ i ∈ V, ∑ j ∈ V,
            if ({i, j} : Finset α) ⊆ S then x i * x j else 0 := by
          apply Finset.sum_congr rfl
          intro S hS
          have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
          rw [sq, Finset.sum_mul_sum]
          symm
          calc ∑ i ∈ V, ∑ j ∈ V, (if ({i, j} : Finset α) ⊆ S then x i * x j else 0)
              = ∑ i ∈ V, if i ∈ S then (∑ j ∈ V, if j ∈ S then x i * x j else 0) else 0 := by
                apply Finset.sum_congr rfl; intro i _
                split_ifs with hi
                · apply Finset.sum_congr rfl; intro j _
                  simp [Finset.insert_subset_iff, hi]
                · apply Finset.sum_eq_zero; intro j _
                  simp [Finset.insert_subset_iff, hi]
            _ = ∑ i ∈ S, ∑ j ∈ S, x i * x j := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
                apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
      _ = ∑ i ∈ V, ∑ j ∈ V, ∑ S ∈ V.powersetCard k,
            if ({i, j} : Finset α) ⊆ S then x i * x j else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ i ∈ V, ∑ j ∈ V,
            (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) *
              (x i * x j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
  rw [hexp, Finset.sum_div]
  have hinner : ∑ i ∈ V, (∑ j ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) *
        (x i * x j)) / (n.choose k : ℝ) =
      (p1 - p2) * (∑ i ∈ V, (x i) ^ 2) + p2 * (∑ i ∈ V, x i) ^ 2 := by
    have hsplit : ∀ i ∈ V, (∑ j ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j)) / (n.choose k : ℝ) =
        (p1 - p2) * (x i) ^ 2 + p2 * (x i * (∑ j ∈ V, x j)) := by
      intro i hi
      rw [Finset.sum_div]
      have hterm : ∀ j ∈ V,
          (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) *
            (x i * x j) / (n.choose k : ℝ) =
          (if j = i then (p1 - p2) * (x i) ^ 2 else 0) + p2 * (x i * x j) := by
        intro j hj
        rw [mul_div_right_comm]
        by_cases hji : j = i
        · subst hji
          have hpair : ({j, j} : Finset α) = {j} := Finset.pair_eq_singleton j
          rw [hpair, hprob1 j hj]; simp; ring
        · rw [hprob2 i hi j hj (Ne.symm hji)]; simp [hji]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' V i,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp [hi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
  rw [hinner, hzero, zero_pow two_ne_zero, mul_zero, add_zero]
  congr 1
  simp only [p1, p2]
  field_simp [hn_pos.ne', hn1_pos.ne']
  ring

/-- Variance upper bound for arbitrary (not necessarily zero-sum) weights:
`Var(X) ≤ m2(n, k) * S2`. -/
theorem subsetSum_variance_le {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hn : 2 ≤ V.card) (hkn : k ≤ V.card) (x : α → ℝ) :
    let Ω := V.powersetCard k
    let N : ℝ := Ω.card
    let μ : ℝ := (∑ S ∈ Ω, ∑ i ∈ S, x i) / N
    (∑ S ∈ Ω, ((∑ i ∈ S, x i) - μ) ^ 2) / N ≤
      ((k : ℝ) * ((V.card : ℝ) - k) / ((V.card : ℝ) * ((V.card : ℝ) - 1))) *
        (∑ i ∈ V, (x i) ^ 2) := by
  intro Ω N μ
  have hn1 : 1 ≤ V.card := by omega
  have hN_eq : N = (V.card.choose k : ℝ) := by simp [N, Ω, Finset.card_powersetCard]
  have hn_pos : (0 : ℝ) < (V.card : ℝ) := by positivity
  set xbar : ℝ := (∑ i ∈ V, x i) / (V.card : ℝ)
  set y : α → ℝ := fun i => x i - xbar
  have hy_zero : ∑ i ∈ V, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, xbar]
    field_simp [hn_pos.ne']
    ring
  have hμ_eq : μ = (k : ℝ) * xbar := by
    simp only [μ, N, Ω, Finset.card_powersetCard, xbar]
    rw [subsetSum_moment_1 V k hn1 hkn x]
    ring
  have hdiff : ∀ S ∈ Ω, (∑ i ∈ S, x i) - μ = ∑ i ∈ S, y i := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hμ_eq]
  rw [Finset.sum_congr rfl (fun S hS => by rw [hdiff S hS]), hN_eq]
  rw [subsetSum_moment_2_zero_sum V k hn hkn y hy_zero]
  have hy_sq : ∑ i ∈ V, (y i) ^ 2 ≤ ∑ i ∈ V, (x i) ^ 2 := by
    have hexp : ∑ i ∈ V, (y i) ^ 2 = (∑ i ∈ V, (x i) ^ 2) - (V.card : ℝ) * xbar ^ 2 := by
      have h1 : ∀ i ∈ V, (y i) ^ 2 = (x i) ^ 2 - 2 * xbar * x i + xbar ^ 2 := fun i _ => by
        simp only [y]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hs : ∑ i ∈ V, x i = (V.card : ℝ) * xbar := by
        simp only [xbar]; field_simp [hn_pos.ne']
      rw [hs]; ring
    rw [hexp]
    have : 0 ≤ (V.card : ℝ) * xbar ^ 2 := by positivity
    linarith
  have hm2_nn : 0 ≤ (k : ℝ) * ((V.card : ℝ) - k) / ((V.card : ℝ) * ((V.card : ℝ) - 1)) := by
    have h1 : (0 : ℝ) ≤ (V.card : ℝ) - k := by
      have : (k : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hkn
      linarith
    have h2 : (0 : ℝ) < (V.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  exact mul_le_mul_of_nonneg_left hy_sq hm2_nn

lemma descFactorial_cast_one (a : ℕ) : (Nat.descFactorial a 1 : ℝ) = (a : ℝ) := by simp

lemma descFactorial_cast_two (a : ℕ) :
    (Nat.descFactorial a 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | a'
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, mul_one]
    push_cast; ring

lemma descFactorial_cast_three (a : ℕ) :
    (Nat.descFactorial a 3 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
  rcases a with _ | _ | a'
  · simp
  · simp [Nat.descFactorial_succ]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, mul_one]
    have h1 : ((a' + 2 - 2 : ℕ) : ℝ) = (a' : ℝ) := by simp
    have h2 : ((a' + 2 - 1 : ℕ) : ℝ) = (a' : ℝ) + 1 := by push_cast; ring
    rw [h1, h2]; push_cast; ring

lemma descFactorial_cast_four (a : ℕ) :
    (Nat.descFactorial a 4 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) * ((a : ℝ) - 3) := by
  rcases a with _ | _ | _ | a'
  · simp
  · simp [Nat.descFactorial_succ]
  · simp [Nat.descFactorial_succ]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, mul_one]
    have h1 : ((a' + 3 - 3 : ℕ) : ℝ) = (a' : ℝ) := by simp
    have h2 : ((a' + 3 - 2 : ℕ) : ℝ) = (a' : ℝ) + 1 := by push_cast; ring
    have h3 : ((a' + 3 - 1 : ℕ) : ℝ) = (a' : ℝ) + 2 := by push_cast; ring
    rw [h1, h2, h3]; push_cast; ring

/-- Exact 3rd moment under zero-sum: `E[X^3] = c3(n, k) * S3`. -/
theorem subsetSum_moment_3_zero_sum {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hn : 3 ≤ V.card) (hkn : k ≤ V.card) (x : α → ℝ) (hzero : ∑ i ∈ V, x i = 0) :
    (∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 3) / (V.card.choose k : ℝ) =
      ((k : ℝ) * ((V.card : ℝ) - k) * ((V.card : ℝ) - 2 * k) /
        ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2))) *
        (∑ i ∈ V, (x i) ^ 3) := by
  set n := V.card
  set p1 : ℝ := (k : ℝ) / (n : ℝ)
  set p2 : ℝ := ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))
  set p3 : ℝ := ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprob3 : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) /
        (n.choose k : ℝ) =
      p3 + (p2 - p3) * ((if i = j then (1 : ℝ) else 0) + (if i = l then 1 else 0) +
        (if j = l then 1 else 0)) +
      (p1 - 3 * p2 + 2 * p3) * (if i = j ∧ i = l then (1 : ℝ) else 0) := by
    intro i hi j hj l hl
    have hsub : ({i, j, l} : Finset α) ⊆ V := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    rw [inclusion_prob V {i, j, l} k hsub hkn]
    by_cases hij : i = j <;> by_cases hil : i = l <;> by_cases hjl : j = l
    · subst hij; subst hil
      have hc : ({i, i, i} : Finset α).card = 1 := by simp
      rw [hc, descFactorial_cast_one, descFactorial_cast_one]; simp [p1, n]; ring
    · exact absurd (hij.symm.trans hil) hjl
    · exact absurd (hij.trans hjl) hil
    · subst hij
      have hc : ({i, i, l} : Finset α).card = 2 := by
        rw [show ({i, i, l} : Finset α) = {i, l} by ext u; simp]
        exact Finset.card_pair hil
      rw [hc, descFactorial_cast_two, descFactorial_cast_two]; simp [hil, p2, n]
    · exact absurd (hil.trans hjl.symm) hij
    · subst hil
      have hc : ({i, j, i} : Finset α).card = 2 := by
        rw [show ({i, j, i} : Finset α) = {i, j} by ext u; simp; tauto]
        exact Finset.card_pair hij
      rw [hc, descFactorial_cast_two, descFactorial_cast_two]; simp [hij, Ne.symm hij, p2, n]
    · subst hjl
      have hc : ({i, j, j} : Finset α).card = 2 := by
        rw [show ({i, j, j} : Finset α) = {i, j} by ext u; simp]
        exact Finset.card_pair hij
      rw [hc, descFactorial_cast_two, descFactorial_cast_two]; simp [hij, p2, n]
    · have hc : ({i, j, l} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
      rw [hc, descFactorial_cast_three, descFactorial_cast_three]; simp [hij, hil, hjl, p3, n]
  have hexp : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 3 =
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l) := by
    calc ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 3
        = ∑ S ∈ V.powersetCard k, ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
            if ({i, j, l} : Finset α) ⊆ S then x i * x j * x l else 0 := by
          apply Finset.sum_congr rfl; intro S hS
          have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
          have hpow : (∑ i ∈ S, x i) ^ 3 = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, x i * x j * x l := by
            rw [pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
          rw [hpow]; symm
          calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
                (if ({i, j, l} : Finset α) ⊆ S then x i * x j * x l else 0)
              = ∑ i ∈ V, if i ∈ S then
                  (∑ j ∈ V, if j ∈ S then
                    (∑ l ∈ V, if l ∈ S then x i * x j * x l else 0) else 0) else 0 := by
                apply Finset.sum_congr rfl; intro i _
                split_ifs with hi
                · apply Finset.sum_congr rfl; intro j _
                  split_ifs with hj
                  · apply Finset.sum_congr rfl; intro l _
                    simp [Finset.insert_subset_iff, hi, hj]
                  · apply Finset.sum_eq_zero; intro l _
                    simp [Finset.insert_subset_iff, hi, hj]
                · apply Finset.sum_eq_zero; intro j _
                  apply Finset.sum_eq_zero; intro l _
                  simp [Finset.insert_subset_iff, hi]
            _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, x i * x j * x l := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
                apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
                apply Finset.sum_congr rfl; intro j _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
      _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ S ∈ V.powersetCard k,
            if ({i, j, l} : Finset α) ⊆ S then x i * x j * x l else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
      _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
            (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
              (x i * x j * x l) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro l _
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
  rw [hexp, Finset.sum_div]
  have h1 : ∑ i ∈ V, (∑ j ∈ V, ∑ l ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
        (x i * x j * x l)) / (n.choose k : ℝ) =
      (p1 - 3 * p2 + 2 * p3) * (∑ i ∈ V, (x i) ^ 3) := by
    have hinner : ∀ i ∈ V, (∑ j ∈ V, ∑ l ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l)) / (n.choose k : ℝ) =
        (p1 - 3 * p2 + 2 * p3) * (x i) ^ 3 + (p2 - p3) * (x i * (∑ j ∈ V, (x j) ^ 2)) := by
      intro i hi
      rw [Finset.sum_div]
      have hterm : ∀ j ∈ V, (∑ l ∈ V,
          (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
            (x i * x j * x l)) / (n.choose k : ℝ) =
          (p2 - p3) * ((x i) ^ 2 * x j) + (p2 - p3) * (x i * (x j) ^ 2) +
          (if i = j then (p1 - 3 * p2 + 2 * p3) * (x i) ^ 3 else 0) := by
        intro j hj
        rw [Finset.sum_div]
        have hl_eq : ∀ l ∈ V,
            (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
              (x i * x j * x l) / (n.choose k : ℝ) =
            (p3 + (p2 - p3) * (if i = j then (1 : ℝ) else 0)) * (x i * x j * x l) +
            (if i = l then (p2 - p3) * (x i * x j * x l) else 0) +
            (if j = l then (p2 - p3) * (x i * x j * x l) else 0) +
            (if i = j ∧ i = l then (p1 - 3 * p2 + 2 * p3) * (x i * x j * x l) else 0) := by
          intro l hl
          rw [mul_div_right_comm, hprob3 i hi j hj l hl]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hl_eq, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        have s1 : ∑ l ∈ V, (p3 + (p2 - p3) * (if i = j then (1 : ℝ) else 0)) * (x i * x j * x l) = 0 := by
          have : ∀ l ∈ V, (p3 + (p2 - p3) * (if i = j then (1 : ℝ) else 0)) * (x i * x j * x l) =
              ((p3 + (p2 - p3) * (if i = j then (1 : ℝ) else 0)) * (x i * x j)) * x l := fun l _ => by ring
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
        have s2 : ∑ l ∈ V, (if i = l then (p2 - p3) * (x i * x j * x l) else 0) =
            (p2 - p3) * ((x i) ^ 2 * x j) := by
          rw [Finset.sum_ite_eq V i]; simp only [hi, ite_true]; ring
        have s3 : ∑ l ∈ V, (if j = l then (p2 - p3) * (x i * x j * x l) else 0) =
            (p2 - p3) * (x i * (x j) ^ 2) := by
          rw [Finset.sum_ite_eq V j]; simp only [hj, ite_true]; ring
        have s4 : ∑ l ∈ V, (if i = j ∧ i = l then (p1 - 3 * p2 + 2 * p3) * (x i * x j * x l) else 0) =
            if i = j then (p1 - 3 * p2 + 2 * p3) * (x i) ^ 3 else 0 := by
          by_cases hij : i = j
          · subst hij; simp only [true_and, ite_true, Finset.sum_ite_eq V i, hi]; ring
          · simp [hij]
        rw [s1, s2, s3, s4, zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have t1 : ∑ j ∈ V, (p2 - p3) * ((x i) ^ 2 * x j) = 0 := by
        have : ∀ j ∈ V, (p2 - p3) * ((x i) ^ 2 * x j) = ((p2 - p3) * (x i) ^ 2) * x j := fun j _ => by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
      have t2 : ∑ j ∈ V, (p2 - p3) * (x i * (x j) ^ 2) = (p2 - p3) * (x i * ∑ j ∈ V, (x j) ^ 2) := by
        have : ∀ j ∈ V, (p2 - p3) * (x i * (x j) ^ 2) = ((p2 - p3) * x i) * (x j) ^ 2 := fun j _ => by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; ring
      have t3 : ∑ j ∈ V, (if i = j then (p1 - 3 * p2 + 2 * p3) * (x i) ^ 3 else 0) =
          (p1 - 3 * p2 + 2 * p3) * (x i) ^ 3 := by
        rw [Finset.sum_ite_eq V i]; simp [hi]
      rw [t1, t2, t3, zero_add, add_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i ∈ V, (p2 - p3) * (x i * ∑ j ∈ V, (x j) ^ 2) = 0 := by
      have : ∀ i ∈ V, (p2 - p3) * (x i * ∑ j ∈ V, (x j) ^ 2) =
          ((p2 - p3) * ∑ j ∈ V, (x j) ^ 2) * x i := fun i _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
    rw [h2, add_zero]
  rw [h1]
  congr 1
  simp only [p1, p2, p3]
  field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne']
  ring

/-- Partition-lattice Möbius identity for 4-tuples `{i, j, l, u}` of elements of `V`. -/
private lemma prob4_mobius {α : Type*} [DecidableEq α] (p1 p2 p3 p4 : ℝ) (i j l u : α) :
    (let c := ({i, j, l, u} : Finset α).card
     if c = 1 then p1 else if c = 2 then p2 else if c = 3 then p3 else p4) =
    p4 +
    (p3 - p4) * ((if i = j then (1 : ℝ) else 0) + (if i = l then 1 else 0) +
      (if i = u then 1 else 0) + (if j = l then 1 else 0) +
      (if j = u then 1 else 0) + (if l = u then 1 else 0)) +
    (p2 - 2 * p3 + p4) * ((if i = j ∧ l = u then (1 : ℝ) else 0) +
      (if i = l ∧ j = u then 1 else 0) + (if i = u ∧ j = l then 1 else 0)) +
    (p2 - 3 * p3 + 2 * p4) * ((if i = j ∧ i = l then (1 : ℝ) else 0) +
      (if i = j ∧ i = u then 1 else 0) + (if i = l ∧ i = u then 1 else 0) +
      (if j = l ∧ j = u then 1 else 0)) +
    (p1 - 7 * p2 + 12 * p3 - 6 * p4) * (if i = j ∧ i = l ∧ i = u then (1 : ℝ) else 0) := by
  have hcard : ({i, j, l, u} : Finset α).card =
      1 + (if l = u then 0 else 1) +
        (if j = l ∨ j = u then 0 else 1) +
        (if i = j ∨ i = l ∨ i = u then 0 else 1) := by
    rw [Finset.card_insert_eq_ite, Finset.card_insert_eq_ite, Finset.card_insert_eq_ite,
      Finset.card_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  dsimp only
  rw [hcard]
  by_cases hij : i = j <;> by_cases hil : i = l <;> by_cases hiu : i = u <;>
    by_cases hjl : j = l <;> by_cases hju : j = u <;> by_cases hlu : l = u
  all_goals
    try (exfalso; grind)
  all_goals
    simp [hij, hil, hiu, hjl, hju, hlu]
  all_goals
    grind

/-- Exact 4th moment under zero-sum: `E[X^4] = c4(n, k) * S4 + c22(n, k) * S2^2`. -/
theorem subsetSum_moment_4_zero_sum {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hn : 4 ≤ V.card) (hkn : k ≤ V.card) (x : α → ℝ) (hzero : ∑ i ∈ V, x i = 0) :
    (∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 4) / (V.card.choose k : ℝ) =
      ((k : ℝ) * ((V.card : ℝ) - k) *
        ((V.card : ℝ) ^ 2 + (V.card : ℝ) - 6 * (k : ℝ) * (V.card : ℝ) + 6 * (k : ℝ) ^ 2) /
        ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) *
        (∑ i ∈ V, (x i) ^ 4) +
      (3 * (k : ℝ) * ((k : ℝ) - 1) * ((V.card : ℝ) - k) * ((V.card : ℝ) - k - 1) /
        ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) *
        (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
  set n := V.card
  set p1 : ℝ := (k : ℝ) / (n : ℝ)
  set p2 : ℝ := ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))
  set p3 : ℝ := ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
  set p4 : ℝ := ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprob4_val : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, ∀ u ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) /
        (n.choose k : ℝ) =
      (let c := ({i, j, l, u} : Finset α).card
       if c = 1 then p1 else if c = 2 then p2 else if c = 3 then p3 else p4) := by
    intro i hi j hj l hl u hu
    have hsub : ({i, j, l, u} : Finset α) ⊆ V := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    rw [inclusion_prob V {i, j, l, u} k hsub hkn]
    have hc_pos : 1 ≤ ({i, j, l, u} : Finset α).card :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    have hc_le : ({i, j, l, u} : Finset α).card ≤ 4 := by
      calc ({i, j, l, u} : Finset α).card
          ≤ ({j, l, u} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({l, u} : Finset α).card + 1 + 1 := by linarith [Finset.card_insert_le j {l, u}]
        _ ≤ ({u} : Finset α).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le l {u}]
        _ = 4 := by simp
    set c := ({i, j, l, u} : Finset α).card
    interval_cases c
    · rw [descFactorial_cast_one, descFactorial_cast_one]; simp [p1, n]
    · rw [descFactorial_cast_two, descFactorial_cast_two]; simp [p2, n]
    · rw [descFactorial_cast_three, descFactorial_cast_three]; simp [p3, n]
    · rw [descFactorial_cast_four, descFactorial_cast_four]; simp [p4, n]
  have hexp : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 4 =
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l * x u) := by
    calc ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 4
        = ∑ S ∈ V.powersetCard k, ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
            if ({i, j, l, u} : Finset α) ⊆ S then x i * x j * x l * x u else 0 := by
          apply Finset.sum_congr rfl; intro S hS
          have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
          have hpow : (∑ i ∈ S, x i) ^ 4 =
              ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, ∑ u ∈ S, x i * x j * x l * x u := by
            have h2 : (∑ i ∈ S, x i) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, x i * x j := by
              rw [sq, Finset.sum_mul_sum]
            have h3 : (∑ i ∈ S, x i) ^ 3 = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, x i * x j * x l := by
              rw [pow_succ, h2, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]
            rw [pow_succ, h3, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro l _
            rw [Finset.mul_sum]
          rw [hpow]; symm
          calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
                (if ({i, j, l, u} : Finset α) ⊆ S then x i * x j * x l * x u else 0)
              = ∑ i ∈ V, if i ∈ S then
                  (∑ j ∈ V, if j ∈ S then
                    (∑ l ∈ V, if l ∈ S then
                      (∑ u ∈ V, if u ∈ S then x i * x j * x l * x u else 0)
                    else 0) else 0) else 0 := by
                apply Finset.sum_congr rfl; intro i _
                split_ifs with hi
                · apply Finset.sum_congr rfl; intro j _
                  split_ifs with hj
                  · apply Finset.sum_congr rfl; intro l _
                    split_ifs with hl
                    · apply Finset.sum_congr rfl; intro u _
                      simp [Finset.insert_subset_iff, hi, hj, hl]
                    · apply Finset.sum_eq_zero; intro u _
                      simp [Finset.insert_subset_iff, hi, hj, hl]
                  · apply Finset.sum_eq_zero; intro l _
                    apply Finset.sum_eq_zero; intro u _
                    simp [Finset.insert_subset_iff, hi, hj]
                · apply Finset.sum_eq_zero; intro j _
                  apply Finset.sum_eq_zero; intro l _
                  apply Finset.sum_eq_zero; intro u _
                  simp [Finset.insert_subset_iff, hi]
            _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, ∑ u ∈ S, x i * x j * x l * x u := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
                apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
                apply Finset.sum_congr rfl; intro j _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
                apply Finset.sum_congr rfl; intro l _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSV]
      _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, ∑ S ∈ V.powersetCard k,
            if ({i, j, l, u} : Finset α) ⊆ S then x i * x j * x l * x u else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          exact Finset.sum_comm
      _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
            (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) *
              (x i * x j * x l * x u) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro l _
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
  -- Evaluate the non-obvious Möbius sums over V^4 under ∑ x = 0:
  have h_iu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    have : ∀ l ∈ V, ∑ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        ((x i) ^ 2 * x j) * x l := by
      intro l _
      have hi : i ∈ V := by assumption
      have h1 : ∀ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          if i = u then x i * x j * x l * x u else 0 := fun u _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq V i]; simp only [hi, ite_true]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  have h_ju : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, (if j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    have : ∀ l ∈ V, ∑ u ∈ V, (if j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (x i * (x j) ^ 2) * x l := by
      intro l _
      have hj : j ∈ V := by assumption
      have h1 : ∀ u ∈ V, (if j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          if j = u then x i * x j * x l * x u else 0 := fun u _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq V j]; simp only [hj, ite_true]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  have h_lu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, (if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, (if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (x i * ∑ l ∈ V, (x l) ^ 2) * x j := by
      intro j _
      have h1 : ∀ l ∈ V, ∑ u ∈ V, (if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          (x i * x j) * (x l) ^ 2 := by
        intro l hl
        have h2 : ∀ u ∈ V, (if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
            if l = u then x i * x j * x l * x u else 0 := fun u _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq V l]; simp only [hl, ite_true]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  have h_t2 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    have : ∀ l ∈ V, ∑ u ∈ V, (if i = j ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (if i = j then (x i) ^ 3 else 0) * x l := by
      intro l _
      by_cases hij : i = j
      · subst hij
        have hi : i ∈ V := by assumption
        have h1 : ∀ u ∈ V, (if i = i ∧ i = u then (1 : ℝ) else 0) * (x i * x i * x l * x u) =
            if i = u then x i * x i * x l * x u else 0 := fun u _ => by simp
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq V i]; simp only [hi, ite_true]; ring
      · simp [hij]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  have h_t3 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, (if i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (x i) ^ 3 * x j := by
      intro j _
      have hi : i ∈ V := by assumption
      have h1 : ∀ l ∈ V, ∑ u ∈ V, (if i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          if i = l then (x i) ^ 3 * x j else 0 := by
        intro l _
        by_cases hil : i = l
        · subst hil
          have h2 : ∀ u ∈ V, (if i = i ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x i * x u) =
              if i = u then x i * x j * x i * x u else 0 := fun u _ => by simp
          rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq V i]; simp only [hi, ite_true]; ring
        · simp [hil]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq V i]; simp only [hi, ite_true]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  have h_t4 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if j = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    have : ∀ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (if j = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (∑ j ∈ V, (x j) ^ 3) * x i := by
      intro i _
      have h1 : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if j = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          (x j) ^ 3 * x i := by
        intro j hj
        have h2 : ∀ l ∈ V, ∑ u ∈ V,
            (if j = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
            if j = l then (x j) ^ 3 * x i else 0 := by
          intro l _
          by_cases hjl : j = l
          · subst hjl
            have h3 : ∀ u ∈ V, (if j = j ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x j * x u) =
                if j = u then x i * x j * x j * x u else 0 := fun u _ => by simp
            rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq V j]; simp only [hj, ite_true]; ring
          · simp [hjl]
        rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq V j]; simp only [hj, ite_true]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  have h_d1 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    have h1 : ∀ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (x i) ^ 2 * ∑ l ∈ V, (x l) ^ 2 := by
      intro i hi
      have h2 : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          if i = j then (x i) ^ 2 * ∑ l ∈ V, (x l) ^ 2 else 0 := by
        intro j _
        by_cases hij : i = j
        · subst hij
          simp only [true_and, ite_true]
          have h3 : ∀ l ∈ V, ∑ u ∈ V,
              (if l = u then (1 : ℝ) else 0) * (x i * x i * x l * x u) =
              (x i) ^ 2 * (x l) ^ 2 := by
            intro l hl
            have h4 : ∀ u ∈ V, (if l = u then (1 : ℝ) else 0) * (x i * x i * x l * x u) =
                if l = u then x i * x i * x l * x u else 0 := fun u _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq V l]; simp only [hl, ite_true]; ring
          rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
        · simp [hij]
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq V i]; simp only [hi, ite_true]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sq]
  have h_d2 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    have h1 : ∀ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (x i) ^ 2 * ∑ j ∈ V, (x j) ^ 2 := by
      intro i hi
      have h2 : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          (x i) ^ 2 * (x j) ^ 2 := by
        intro j hj
        have h3 : ∀ l ∈ V, ∑ u ∈ V,
            (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
            if i = l then (x i) ^ 2 * (x j) ^ 2 else 0 := by
          intro l _
          by_cases hil : i = l
          · subst hil
            simp only [true_and, ite_true]
            have h4 : ∀ u ∈ V, (if j = u then (1 : ℝ) else 0) * (x i * x j * x i * x u) =
                if j = u then x i * x j * x i * x u else 0 := fun u _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq V j]; simp only [hj, ite_true]; ring
          · simp [hil]
        rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq V i]; simp only [hi, ite_true]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sq]
  have h_d3 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    have h1 : ∀ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        (x i) ^ 2 * ∑ j ∈ V, (x j) ^ 2 := by
      intro i hi
      have h2 : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
          (x i) ^ 2 * (x j) ^ 2 := by
        intro j hj
        have h3 : ∀ l ∈ V, ∑ u ∈ V,
            (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
            if j = l then (x i) ^ 2 * (x j) ^ 2 else 0 := by
          intro l _
          by_cases hjl : j = l
          · subst hjl
            simp only [and_true, ite_true]
            have h4 : ∀ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x j * x j * x u) =
                if i = u then x i * x j * x j * x u else 0 := fun u _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq V i]; simp only [hi, ite_true]; ring
          · simp [hjl]
        rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq V j]; simp only [hj, ite_true]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sq]
  have h_q : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      ∑ i ∈ V, (x i) ^ 4 := by
    apply Finset.sum_congr rfl; intro i hi
    have h1 : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (if i = j ∧ i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        if i = j then (x i) ^ 4 else 0 := by
      intro j _
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ite_true]
        have h2 : ∀ l ∈ V, ∑ u ∈ V,
            (if i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x i * x l * x u) =
            if i = l then (x i) ^ 4 else 0 := by
          intro l _
          by_cases hil : i = l
          · subst hil
            simp only [true_and, ite_true]
            have h3 : ∀ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x i * x i * x u) =
                if i = u then x i * x i * x i * x u else 0 := fun u _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq V i]; simp only [hi, ite_true]; ring
          · simp [hil]
        rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq V i]; simp only [hi, ite_true]
      · simp [hij]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq V i]; simp only [hi, ite_true]
  -- Combine via prob4_mobius:
  rw [hexp, Finset.sum_div]
  have hterm : ∑ i ∈ V, (∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) *
        (x i * x j * x l * x u)) / (n.choose k : ℝ) =
      (p1 - 7 * p2 + 12 * p3 - 6 * p4) * (∑ i ∈ V, (x i) ^ 4) +
      3 * (p2 - 2 * p3 + p4) * (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    have hrew : ∀ i ∈ V, (∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l * x u)) / (n.choose k : ℝ) =
        ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (p4 * (x i * x j * x l * x u) +
          (p3 - p4) * ((if i = j then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p3 - p4) * ((if i = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p3 - p4) * ((if i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p3 - p4) * ((if j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p3 - p4) * ((if j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p3 - p4) * ((if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 2 * p3 + p4) * ((if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 2 * p3 + p4) * ((if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 2 * p3 + p4) * ((if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 3 * p3 + 2 * p4) * ((if i = j ∧ i = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 3 * p3 + 2 * p4) * ((if i = j ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 3 * p3 + 2 * p4) * ((if i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p2 - 3 * p3 + 2 * p4) * ((if j = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
          (p1 - 7 * p2 + 12 * p3 - 6 * p4) * ((if i = j ∧ i = l ∧ i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u))) := by
      intro i hi
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro l hl
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro u hu
      rw [mul_div_right_comm, hprob4_val i hi j hj l hl u hu, prob4_mobius]
      ring
    rw [Finset.sum_congr rfl hrew]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
    rw [h_iu, h_ju, h_lu, h_t2, h_t3, h_t4, h_d1, h_d2, h_d3, h_q]
    ring
  rw [hterm]
  have hc4 : p1 - 7 * p2 + 12 * p3 - 6 * p4 =
      (k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) ^ 2 + (n : ℝ) - 6 * (k : ℝ) * (n : ℝ) + 6 * (k : ℝ) ^ 2) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    simp only [p1, p2, p3, p4]
    field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hn3_pos.ne']
    ring
  have hc22 : 3 * (p2 - 2 * p3 + p4) =
      3 * (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    simp only [p2, p3, p4]
    field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hn3_pos.ne']
    ring
  rw [hc4, hc22]

/-! ### Universal Weak MMS Bound -/

/-- Universal Weak MMS bound: for all `k ≥ 2`, `m = V.card ≥ 6 * k`, and any weights `w` with
`∑ i ∈ V, w i ≥ 0`, at least `(9/20) * (m - 1).choose (k - 1)` subsets of size `k` have
nonnegative sum. -/
theorem weak_mms_finset {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hm : 6 * k ≤ V.card) (w : α → ℝ) (hw : 0 ≤ ∑ i ∈ V, w i) :
    (9 / 20 : ℝ) * ((V.card - 1).choose (k - 1) : ℝ) ≤ (nonnegSubsetCountOn V k w : ℝ) := by
  classical
  set m := V.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 12 ≤ m := by omega
    positivity
  -- Shift to zero-sum:
  set c : ℝ := (∑ i ∈ V, w i) / (m : ℝ)
  have hc : 0 ≤ c := div_nonneg hw hm_pos.le
  set y : α → ℝ := fun i => w i - c
  have hy_zero : ∑ i ∈ V, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, c]
    field_simp [hm_pos.ne']
    ring
  have hshift : (nonnegSubsetCountOn V k y : ℝ) ≤ (nonnegSubsetCountOn V k w : ℝ) :=
    Nat.cast_le.mpr (nonnegSubsetCountOn_shift_le V k w c hc)
  suffices hgoal : (9 / 20 : ℝ) * ((m - 1).choose (k - 1) : ℝ) ≤ (nonnegSubsetCountOn V k y : ℝ) by
    linarith
  set S2 : ℝ := ∑ i ∈ V, (y i) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases hS2_zero : S2 = 0
  · rw [nonnegSubsetCountOn_of_zero_sq V k y hS2_zero]
    have hch : (m - 1).choose (k - 1) ≤ m.choose k := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hm1, hk1, Nat.choose_succ_succ]
      omega
    have h1 : ((m - 1).choose (k - 1) : ℝ) ≤ (m.choose k : ℝ) := Nat.cast_le.mpr hch
    have h2 : (0 : ℝ) ≤ ((m - 1).choose (k - 1) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2_zero)
    set Ω := V.powersetCard k
    have hkm : k ≤ m := by omega
    have hΩ_card : Ω.card = m.choose k := Finset.card_powersetCard k V
    have hΩ_ne : Ω.Nonempty := Finset.card_pos.mp (hΩ_card ▸ Nat.choose_pos hkm)
    have hΩ_pos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
    have hm1 : 1 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    have hm4 : 4 ≤ m := by omega
    have hm_r : (6 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by linarith
    have hmk_pos : (0 : ℝ) < (m : ℝ) - k := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    -- Moments of X = ∑ i ∈ S, y i on Ω:
    have hmean : ∑ S ∈ Ω, ∑ i ∈ S, y i = 0 := by
      have h1 := subsetSum_moment_1 V k hm1 hkm y
      rw [hy_zero, mul_zero, div_eq_zero_iff] at h1
      exact h1.resolve_right hΩ_pos.ne'
    have hE2 := subsetSum_moment_2_zero_sum V k hm2 hkm y hy_zero
    have hE4 := subsetSum_moment_4_zero_sum V k hm4 hkm y hy_zero
    have hsq_pos : 0 < ∑ S ∈ Ω, (∑ i ∈ S, y i) ^ 2 := by
      have hm2_pos : 0 < (k : ℝ) * ((m : ℝ) - k) / ((m : ℝ) * ((m : ℝ) - 1)) := by positivity
      have hprod : 0 < ((k : ℝ) * ((m : ℝ) - k) / ((m : ℝ) * ((m : ℝ) - 1))) * S2 :=
        mul_pos hm2_pos hS2_pos
      rw [← hE2] at hprod
      exact (div_pos_iff_of_pos_right hΩ_pos).mp hprod
    have hqb := quartic_nonneg_bound Ω hΩ_ne (fun S => ∑ i ∈ S, y i) hmean hsq_pos
    rw [hΩ_card] at hqb
    -- Upper bound E[X^4] using S4 ≤ S2^2 and c4 > 0:
    have hS4_le : ∑ i ∈ V, (y i) ^ 4 ≤ S2 ^ 2 := by
      have hsq_eq : S2 ^ 2 = ∑ i ∈ V, ∑ j ∈ V, (y i) ^ 2 * (y j) ^ 2 := by
        simp only [S2, sq, Finset.sum_mul_sum]
      rw [hsq_eq]
      apply Finset.sum_le_sum
      intro i hi
      have h4 : (y i) ^ 4 = (y i) ^ 2 * (y i) ^ 2 := by ring
      rw [h4]
      exact Finset.single_le_sum (f := fun j => (y i) ^ 2 * (y j) ^ 2) (fun j _ => by positivity) hi
    have hc4_pos : 0 < (k : ℝ) * ((m : ℝ) - k) *
        ((m : ℝ) ^ 2 + (m : ℝ) - 6 * (k : ℝ) * (m : ℝ) + 6 * (k : ℝ) ^ 2) /
        ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
      have hnum : 0 < (m : ℝ) ^ 2 + (m : ℝ) - 6 * (k : ℝ) * (m : ℝ) + 6 * (k : ℝ) ^ 2 := by
        nlinarith
      positivity
    have hE4_le : (∑ S ∈ Ω, (∑ i ∈ S, y i) ^ 4) / (m.choose k : ℝ) ≤
        ((k : ℝ) * ((m : ℝ) - k) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
          3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) /
        ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2 := by
      rw [hE4]
      have h1 : ((k : ℝ) * ((m : ℝ) - k) *
          ((m : ℝ) ^ 2 + (m : ℝ) - 6 * (k : ℝ) * (m : ℝ) + 6 * (k : ℝ) ^ 2) /
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (∑ i ∈ V, (y i) ^ 4) ≤
          ((k : ℝ) * ((m : ℝ) - k) *
          ((m : ℝ) ^ 2 + (m : ℝ) - 6 * (k : ℝ) * (m : ℝ) + 6 * (k : ℝ) ^ 2) /
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2 :=
        mul_le_mul_of_nonneg_left hS4_le hc4_pos.le
      have hsum_coeff :
          (k : ℝ) * ((m : ℝ) - k) *
            ((m : ℝ) ^ 2 + (m : ℝ) - 6 * (k : ℝ) * (m : ℝ) + 6 * (k : ℝ) ^ 2) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) +
          3 * (k : ℝ) * ((k : ℝ) - 1) * ((m : ℝ) - k) * ((m : ℝ) - k - 1) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) =
          (k : ℝ) * ((m : ℝ) - k) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
            3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
        field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne']
        ring
      have h2 := add_le_add_right h1
        ((3 * (k : ℝ) * ((k : ℝ) - 1) * ((m : ℝ) - k) * ((m : ℝ) - k - 1) /
          ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2)
      have h3 :
          ((k : ℝ) * ((m : ℝ) - k) *
            ((m : ℝ) ^ 2 + (m : ℝ) - 6 * (k : ℝ) * (m : ℝ) + 6 * (k : ℝ) ^ 2) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2 +
          (3 * (k : ℝ) * ((k : ℝ) - 1) * ((m : ℝ) - k) * ((m : ℝ) - k - 1) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2 =
          ((k : ℝ) * ((m : ℝ) - k) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
            3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2 := by
        rw [← add_mul, hsum_coeff]
      linarith
    -- Show the ratio (m - k)*(m - 2)*(m - 3) ≥ (m - 1)*(m^2 - 3*k*m + 3*k^2 - 2*m + 3):
    have hpoly : (m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) + 3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3 > 0 := by
      nlinarith
    have hratio_ge_one :
        ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) + 3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) ≤
        ((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
      -- Let d = m - 6k ≥ 0, w = k - 2 ≥ 0
      set d : ℝ := (m : ℝ) - 6 * (k : ℝ)
      set w : ℝ := (k : ℝ) - 2
      have hd : 0 ≤ d := by linarith
      have hw : 0 ≤ w := by linarith
      have hm_eq : (m : ℝ) = 6 * (w + 2) + d := by simp only [d, w]; ring
      have hk_eq : (k : ℝ) = w + 2 := by simp only [w]; ring
      rw [hm_eq, hk_eq]
      nlinarith [sq_nonneg d, sq_nonneg w, mul_nonneg hd hw,
        mul_nonneg (sq_nonneg d) hw, mul_nonneg hd (sq_nonneg w)]
    -- Combine: P(X ≥ 0) ≥ (9/20) * E2^2 / E4 ≥ (9/20) * (k / m):
    have hprob_ge : (9 / 20 : ℝ) * ((k : ℝ) / (m : ℝ)) ≤
        ((Ω.filter (fun S => 0 ≤ ∑ i ∈ S, y i)).card : ℝ) / (m.choose k : ℝ) := by
      have hE4_pos := hqb.1
      have hbound := hqb.2
      have hstep : (9 / 20 : ℝ) * ((k : ℝ) / (m : ℝ)) ≤
          (9 / 20 : ℝ) * ((∑ S ∈ Ω, (∑ i ∈ S, y i) ^ 2) / (m.choose k : ℝ)) ^ 2 /
            ((∑ S ∈ Ω, (∑ i ∈ S, y i) ^ 4) / (m.choose k : ℝ)) := by
        rw [le_div_iff₀ hE4_pos]
        have hE2_sq : ((∑ S ∈ Ω, (∑ i ∈ S, y i) ^ 2) / (m.choose k : ℝ)) ^ 2 =
            ((k : ℝ) * ((m : ℝ) - k) / ((m : ℝ) * ((m : ℝ) - 1))) ^ 2 * S2 ^ 2 := by
          rw [hE2]; ring
        rw [hE2_sq]
        calc (9 / 20 : ℝ) * ((k : ℝ) / (m : ℝ)) * ((∑ S ∈ Ω, (∑ i ∈ S, y i) ^ 4) / (m.choose k : ℝ))
            ≤ (9 / 20 : ℝ) * ((k : ℝ) / (m : ℝ)) *
                (((k : ℝ) * ((m : ℝ) - k) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
                  3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) /
                ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2) :=
              mul_le_mul_of_nonneg_left hE4_le (by positivity)
          _ ≤ (9 / 20 : ℝ) * (((k : ℝ) * ((m : ℝ) - k) / ((m : ℝ) * ((m : ℝ) - 1))) ^ 2 * S2 ^ 2) := by
              have hden_pos : 0 < (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
                positivity
              have hdiff :
                  (9 / 20 : ℝ) * (((k : ℝ) * ((m : ℝ) - k) / ((m : ℝ) * ((m : ℝ) - 1))) ^ 2 * S2 ^ 2) -
                  (9 / 20 : ℝ) * ((k : ℝ) / (m : ℝ)) *
                    (((k : ℝ) * ((m : ℝ) - k) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
                      3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) /
                    ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * S2 ^ 2) =
                  (9 / 20 : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) - k) * S2 ^ 2 *
                    (((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3) -
                     ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
                       3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3)) /
                  ((m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
                field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne']
              have hnn : 0 ≤ (9 / 20 : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) - k) * S2 ^ 2 *
                    (((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3) -
                     ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
                       3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3)) /
                  ((m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
                apply div_nonneg _ hden_pos.le
                have hsub_nn : 0 ≤ ((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3) -
                     ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * (k : ℝ) * (m : ℝ) +
                       3 * (k : ℝ) ^ 2 - 2 * (m : ℝ) + 3) := by linarith
                positivity
              linarith
      exact hstep.trans hbound
    -- Multiply by m.choose k and use k * (m.choose k) = m * ((m - 1).choose (k - 1)):
    have hch_id : (k : ℝ) * (m.choose k : ℝ) = (m : ℝ) * ((m - 1).choose (k - 1) : ℝ) := by
      have hnat : k * m.choose k = m * (m - 1).choose (k - 1) := by
        have hm' : (m - 1) + 1 = m := by omega
        have hk' : (k - 1) + 1 = k := by omega
        have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        rw [hm', hk'] at h
        linarith [mul_comm k (m.choose k)]
      exact_mod_cast hnat
    rw [nonnegSubsetCountOn_eq_card_filter]
    rw [le_div_iff₀ hΩ_pos] at hprob_ge
    have hmul : (9 / 20 : ℝ) * ((k : ℝ) / (m : ℝ)) * (m.choose k : ℝ) =
        (9 / 20 : ℝ) * ((m - 1).choose (k - 1) : ℝ) := by
      field_simp [hm_pos.ne']
      linarith [hch_id]
    linarith

end MMSLinear
