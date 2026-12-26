# A Linear Bound on the Manickam–Miklós–Singhi Conjecture (Lean 4)

Formalized in Lean 4 by **Gemini Neon**.

This repository contains a complete, self-contained, sorry-free Lean 4 formalization of the linear bound for the Manickam–Miklós–Singhi conjecture (`ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy`) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean), proving the conjecture for all $n \ge 200k$.

## Target Theorem

```lean
theorem ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy :
    ∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ k → C * k ≤ n → ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x
```

## Proof Overview ($C = 200$)

The proof is organized into four Lean 4 modules (3,427 lines total across `Solution.lean` and `Solution/*.lean`):

1. **`Solution/MomentsAndQuartic.lean`** (1,400 lines):
   - Exact sampling-without-replacement moments (order 1–4) for subset sums on a finite set.
   - Cantelli's one-sided inequality (`cantelli_neg_bound`, `cantelli_nonneg`).
   - Quartic sum-of-squares indicator bounds (`quartic_indicator_P2`, `quartic_indicator_P32`, `skew_quartic_32_bound`).
   - Weak MMS bound (`weak_mms_finset`): for $k \ge 2$, $|V| \ge 6k$, and $\sum_{i \in V} w_i \ge 0$, at least $\frac{9}{20} \binom{|V|-1}{k-1}$ subsets of size $k$ have nonnegative sum.
2. **`Solution/OutlierReduction.lean`** (491 lines):
   - Base case $k = 1$ (`mms_k_one`) and vertex-splitting decomposition (`nonnegSubsetCountOn_split`).
   - Negative-Cantelli regime (`mms_of_large_neg`): if any $\ell^2$-normalized weight satisfies $x_{i_0} \le -3/4$, Cantelli's inequality on $V \setminus \{i_0\}$ directly yields $\binom{n-1}{k-1}$.
   - Bounded-entry regime (`mms_of_bounded_entries`): if $-3/4 \le x_i \le 1/2$ for all $i$, the single skew quartic polynomial $P_{3/2}(t) = \frac{3}{2}t + 2t^2 - \frac{1}{2}t^3 - t^4 \le 2 \cdot \mathbf{1}_{t \ge 0}$ directly yields $\binom{n-1}{k-1}$.
   - Dichotomy (`heavy_positive_or_mms`): reduces all remaining instances to a heavy positive vertex $i_0 \in V$ with $y_{i_0} = 1$, $\sum_{i \in V \setminus \{i_0\}} y_i = -1$, and $\sum_{i \in V \setminus \{i_0\}} y_i^2 \le 3$.
3. **`Solution/JohnsonContraction.lean`** (1,466 lines):
   - Elementary proof of the $L^2$ contraction of the Johnson down operator $D_{k \to s}$ on mean-zero functions via the 1-step down–up commutator identity (`commutator_norm_sq`, `upOp1_contraction`, `downOp1_contraction`, `downOp_contraction`), yielding a centered expander mixing lemma (`centered_expander_mixing`).
   - Down–up stay probability bound (`down_up_stay_prob`) for high-sum subsets $A(M) = \{S \in \binom{U}{k} : y(S) > M\}$ at $s = \lfloor k/10 \rfloor$.
   - Cantelli disjoint-failure bound (`cantelli_disjoint_fail_bound`) for $S \in G \setminus A(M)$.
   - One-layer double-counting closure (`mms_of_heavy_positive`) proving $|B| \le |G|$, hence $\binom{n-1}{k-1} \le \text{nonnegSubsetCount}(n, k, x)$.
4. **`Solution.lean`** (70 lines):
   - Assembles `mms_k_one`, `heavy_positive_or_mms`, and `mms_of_heavy_positive` with explicit constant $C = 200$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` succeeds with 0 errors, 0 warnings, and 0 `sorry`s in `Solution`.
- **Axioms**: `#print axioms ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy` depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **`pp.all` Parity**: `set_option pp.all true` comparison of `#print nonnegSubsetCount` and `#check @manickam_miklos_singhi_conjecture.variants.pokrovskiy` between `Challenge` and `Solution` has 0 diff.

## References

- N. Manickam and D. Miklós, *On the number of nonnegative partial sums of a nonnegative sum*, Colloq. Math. Soc. János Bolyai 52 (1988), 385–392.
- N. Manickam and N. M. Singhi, *First distribution invariants and EKR theorems*, J. Combin. Theory Ser. A 48 (1988), 91–103.
- A. Pokrovskiy, *A linear bound on the Manickam–Miklós–Singhi conjecture*, J. Combin. Theory Ser. A 133 (2015), 280–306 ([arXiv:1308.2176](https://arxiv.org/abs/1308.2176)).
- S. Petkov, *The Manickam–Miklós–Singhi conjecture for all $n \ge 10k$ via quartic SOS moments, Johnson down–up contraction, and three-layer Abel double-counting* (2026).
- Problem statement from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Attribution & License

- **Formalization**: Completed by **Gemini Neon**.
- **Author / Maintainer**: Hong Haomiao (洪浩淼, [`@dumbjack`](https://github.com/dumbjack), `281856524+dumbjack@users.noreply.github.com`).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE)).
