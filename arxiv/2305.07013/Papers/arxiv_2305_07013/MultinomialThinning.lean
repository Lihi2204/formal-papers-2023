module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07013.MultinomialChannel

/-!
# Multinomial Sub-Vector Thinning (Lemma 4 and Appendix A-D)

This module formalizes multinomial sub-vector thinning (`\label{lemma:multinom_conditional}`,
Section IV and Appendix A-D) in both its full-$k_2$-tuple replenished kernel form and its
$(k_2 - 1)$-prefix marginal form, together with a counterexample refuting the unreplenished
full-$k_2$-tuple reading, from Chaitanya Goswami, Amanda Merkley, and Pulkit Grover, *Computing
Unique Information for Poisson and Multinomial Systems* (`arXiv:2305.07013v1`), building on
`Papers.arxiv_2305_07013.MultinomialChannel`.

## Main declarations

* `Papers.arxiv_2305_07013.replenishLast`,
  `Papers.arxiv_2305_07013.multinomialThinKernel`,
  `Papers.arxiv_2305_07013.bind_multinomialMeasure_multinomialThinKernel`,
  `Papers.arxiv_2305_07013.multinomialThinKernel_comp_multinomialChannelKernel`,
  `Papers.arxiv_2305_07013.bind_multinomialMeasure_map_prefixProj`,
  `Papers.arxiv_2305_07013.not_bind_multinomialMeasure_unreplenished_eq`:
  both valid forms of multinomial sub-vector thinning (full $k_2$-tuple with unsampled trials
  absorbed into the last class, and $(k_2 - 1)$-prefix marginal of the unreplenished conditional
  multinomial) together with a counterexample refuting the unreplenished full-$k_2$-tuple reading.

## Source correspondence

* Section IV (`\label{lemma:multinom_conditional}`, lines 621–634) and Appendix A-D
  (`\label{appx:proof-lemma-multinomial}`, lines 1252–1323): `replenishLast`,
  `multinomialThinKernel`, `bind_multinomialMeasure_multinomialThinKernel`,
  `multinomialThinKernel_comp_multinomialChannelKernel`,
  `bind_multinomialMeasure_map_prefixProj`, `not_bind_multinomialMeasure_unreplenished_eq`.

## Formalization Notes

* In Section IV, Lemma 4 (`\label{lemma:multinom_conditional}`, lines 621–630) of
  `arXiv:2305.07013v1`, writing $Z \mid Y \sim \mathrm{Multinomial}(\mathbf{z}; \sum_{j \in
  \mathcal{I}} Y_j, \mathbf{q})$ directly on the full $k_2$-component count vector $\mathbf{z} \in
  \mathbb{N}_0^{k_2}$ gives total count $\sum_{i=1}^{k_2} Z_i = \sum_{j \in \mathcal{I}} Y_j$,
  which cannot have marginal $\mathrm{Multinomial}(n, \mathbf{q}^*)$ (supported on $\sum_{i=1}^{k_2}
  z_i = n$) whenever $\mathcal{I} \subsetneq [k_1]$ and $n \ge 1$ with positive weights on
  $\mathcal{I}^c$ (`not_bind_multinomialMeasure_unreplenished_eq`). In Appendix A-D
  (`\label{appx:proof-lemma-multinomial}`, line 1260), the authors parameterize a $k_2$-class
  multinomial by its first $k_2 - 1$ free counts $(z_1, \dots, z_{k_2 - 1})$, under which the
  $(k_2 - 1)$-prefix marginal of the unreplenished conditional multinomial equals the
  $(k_2 - 1)$-prefix marginal of $\mathrm{Multinomial}(n, \mathbf{q}^*)$ literally
  (`bind_multinomialMeasure_map_prefixProj`), and the corresponding full $k_2$-tuple law on
  $\sum_{i=1}^{k_2} z_i = n$ places the unsampled trials $\sum_{j \in \mathcal{I}^c} Y_j$ into the
  $k_2$-th class (`multinomialThinKernel`, `bind_multinomialMeasure_multinomialThinKernel`).
-/

public section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_07013

/-! ### Multinomial sub-vector thinning (`\label{lemma:multinom_conditional}`, Appendix A-D) -/

section MultinomialThinning

private lemma lintegral_multinomialMeasure {k : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin k)) (g : (Fin k → ℕ) → ℝ≥0∞) :
    ∫⁻ y, g y ∂TauCeti.Probability.multinomialMeasure n p =
      ∑ y ∈ Finset.piAntidiag Finset.univ n,
        TauCeti.Probability.multinomialWeight p.weights y * g y := by
  rw [TauCeti.Probability.multinomialMeasure_def, lintegral_finsetSum_measure]
  refine Finset.sum_congr (Finset.ext fun y ↦ by simp [Finset.mem_piAntidiag]) fun y _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]

private lemma multinomialMeasure_map_singleton {k k₂ : ℕ} (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin k)) (f : (Fin k → ℕ) → (Fin k₂ → ℕ)) (z : Fin k₂ → ℕ) :
    (TauCeti.Probability.multinomialMeasure n p).map f {z} =
      ∑ y ∈ Finset.piAntidiag Finset.univ n,
        if f y = z then TauCeti.Probability.multinomialWeight p.weights y else 0 := by
  have hpre : MeasurableSet (f ⁻¹' {z}) :=
    (measurableSet_singleton z).preimage Measurable.of_discrete
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z),
    ← lintegral_indicator_one hpre, lintegral_multinomialMeasure]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyz : f y = z <;> simp [Set.indicator, hyz]

/-- Adds the unsampled count $\sum_{j \in \mathcal{I}^c} y_j$ into `lastClassIdx hk₂` while keeping
all earlier coordinates $i \ne \mathrm{lastClassIdx}\, hk_2$ unchanged. -/
def replenishLast {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) (w : Fin k₂ → ℕ) : Fin k₂ → ℕ :=
  fun i ↦ if i = lastClassIdx hk₂ then w i + ∑ j ∈ Iᶜ, y j else w i

/-- Definitional unfolding of `replenishLast`. -/
theorem replenishLast_def {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) (w : Fin k₂ → ℕ) :
    replenishLast hk₂ I y w =
      fun i ↦ if i = lastClassIdx hk₂ then w i + ∑ j ∈ Iᶜ, y j else w i := by rfl

@[simp]
theorem replenishLast_last {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) (w : Fin k₂ → ℕ) :
    replenishLast hk₂ I y w (lastClassIdx hk₂) = w (lastClassIdx hk₂) + ∑ j ∈ Iᶜ, y j := by
  simp [replenishLast]

theorem replenishLast_of_ne {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) (w : Fin k₂ → ℕ) {i : Fin k₂} (hi : i ≠ lastClassIdx hk₂) :
    replenishLast hk₂ I y w i = w i := by simp [replenishLast, hi]

@[simp]
theorem prefixProj_replenishLast {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) (w : Fin k₂ → ℕ) :
    prefixProj hk₂ (replenishLast hk₂ I y w) = prefixProj hk₂ w := by
  ext i
  rw [prefixProj_apply, prefixProj_apply, replenishLast_of_ne]
  exact (ne_lastClassIdx_iff_val_lt hk₂ _).mpr i.2

theorem sum_replenishLast {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) (w : Fin k₂ → ℕ) :
    ∑ i : Fin k₂, replenishLast hk₂ I y w i = (∑ i : Fin k₂, w i) + ∑ j ∈ Iᶜ, y j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastClassIdx hk₂)),
    ← Finset.add_sum_erase _ w (Finset.mem_univ (lastClassIdx hk₂)), replenishLast_last]
  have herase :
      ∑ i ∈ Finset.univ.erase (lastClassIdx hk₂), replenishLast hk₂ I y w i =
        ∑ i ∈ Finset.univ.erase (lastClassIdx hk₂), w i :=
    Finset.sum_congr rfl fun i hi ↦ replenishLast_of_ne hk₂ I y w (Finset.ne_of_mem_erase hi)
  rw [herase]; omega

theorem replenishLast_injective {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (y : Fin k₁ → ℕ) : Function.Injective (replenishLast hk₂ I y) := by
  intro w₁ w₂ heq; ext i; have hi := congr_fun heq i
  by_cases hlast : i = lastClassIdx hk₂
  · subst hlast; simp only [replenishLast_last] at hi; omega
  · simpa [replenishLast_of_ne hk₂ I y _ hlast] using hi

/-- The **multinomial thinning transition kernel** on full $k_2$-tuples: given count vector
$\mathbf{y} \in \mathrm{Fin}\, k_1 \to \mathbb{N}$, sample $\mathbf{w} \sim
\mathrm{Multinomial}(\sum_{j \in \mathcal{I}} y_j, \mathbf{q})$ and add the unsampled count
$\sum_{j \in \mathcal{I}^c} y_j$ into `lastClassIdx hk₂`. -/
noncomputable def multinomialThinKernel {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (q : StdSimplex ℝ≥0 (Fin k₂)) : Kernel (Fin k₁ → ℕ) (Fin k₂ → ℕ) where
  toFun y :=
    (TauCeti.Probability.multinomialMeasure (∑ j ∈ I, y j) q).map (replenishLast hk₂ I y)
  measurable' := Measurable.of_discrete

@[simp, grind =]
theorem multinomialThinKernel_apply {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (I : Finset (Fin k₁))
    (q : StdSimplex ℝ≥0 (Fin k₂)) (y : Fin k₁ → ℕ) :
    multinomialThinKernel hk₂ I q y =
      (TauCeti.Probability.multinomialMeasure (∑ j ∈ I, y j) q).map (replenishLast hk₂ I y) := by
  rfl

/-- `multinomialThinKernel hk₂ I q` is a Markov transition kernel. -/
instance isMarkovKernel_multinomialThinKernel {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    IsMarkovKernel (multinomialThinKernel hk₂ I q) := by
  refine ⟨fun y ↦ ?_⟩
  rw [multinomialThinKernel_apply,
    Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable]
  exact TauCeti.Probability.isProbabilityMeasure_multinomialMeasure _ q

theorem map_prefixProj_multinomialThinKernel {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) (y : Fin k₁ → ℕ) :
    (multinomialThinKernel hk₂ I q y).map (prefixProj hk₂) =
      (TauCeti.Probability.multinomialMeasure (∑ j ∈ I, y j) q).map (prefixProj hk₂) := by
  rw [multinomialThinKernel_apply, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext w i; exact congr_fun (prefixProj_replenishLast hk₂ I y w) i

private lemma multinomial_mul_multinomial_update_eq {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (I : Finset (Fin k₁)) {n : ℕ} {y : Fin k₁ → ℕ} {z : Fin k₂ → ℕ}
    (hy : ∑ j, y j = n) (hz : ∑ i, z i = n)
    (hle : ∑ i ∈ Finset.univ.erase (lastClassIdx hk₂), z i ≤ ∑ j ∈ I, y j) :
    let last := lastClassIdx hk₂
    let zs := ∑ i ∈ Finset.univ.erase last, z i
    let u := ∑ j ∈ I, y j - zs
    Nat.multinomial Finset.univ y * Nat.multinomial Finset.univ (Function.update z last u) =
      Nat.multinomial Finset.univ z * (z last).choose u *
        Nat.multinomial I y * Nat.multinomial Iᶜ y := by
  intro last zs u
  change zs ≤ ∑ j ∈ I, y j at hle
  have hy_split : ∑ j ∈ I, y j + ∑ j ∈ Iᶜ, y j = n := by
    rw [add_comm, Finset.sum_compl_add_sum, hy]
  have hz_split : z last + zs = n :=
    (Finset.add_sum_erase Finset.univ z (Finset.mem_univ last)).trans hz
  have hu_le : u ≤ z last := by omega
  have hyI : ∑ j ∈ I, y j = zs + u := by omega
  have hyIc : ∑ j ∈ Iᶜ, y j = z last - u := by omega
  let w : Fin k₂ → ℕ := Function.update z last u
  have hw_sum : ∑ i : Fin k₂, w i = zs + u := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ last)]
    have herase : ∑ i ∈ Finset.univ.erase last, w i = zs :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) u z
    simp only [w, Function.update_self, herase, add_comm]
  have hw_prod_fac :
      ∏ i : Fin k₂, (w i).factorial =
        u.factorial * ∏ i ∈ Finset.univ.erase last, (z i).factorial := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (w i).factorial) (Finset.mem_univ last)]
    congr 1
    · simp [w]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp [w, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hz_prod_fac :
      ∏ i : Fin k₂, (z i).factorial =
        (z last).factorial * ∏ i ∈ Finset.univ.erase last, (z i).factorial :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (z i).factorial) (Finset.mem_univ last)).symm
  have hy_prod_fac :
      ∏ j : Fin k₁, (y j).factorial =
        (∏ j ∈ I, (y j).factorial) * (∏ j ∈ Iᶜ, (y j).factorial) := by
    rw [mul_comm, Finset.prod_compl_mul_prod]
  have hspec_y := (Nat.multinomial_spec Finset.univ y).trans (by rw [hy])
  have hspec_w := (Nat.multinomial_spec Finset.univ w).trans (by rw [hw_sum])
  have hspec_z := (Nat.multinomial_spec Finset.univ z).trans (by rw [hz])
  have hspec_I := (Nat.multinomial_spec I y).trans (by rw [hyI])
  have hspec_Ic := (Nat.multinomial_spec Iᶜ y).trans (by rw [hyIc])
  have hchoose := Nat.choose_mul_factorial_mul_factorial hu_le
  have hpos : 0 < (∏ j : Fin k₁, (y j).factorial) * (∏ i : Fin k₂, (w i).factorial) :=
    Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  refine Nat.mul_left_cancel hpos ?_
  have hLHS :
      ((∏ j : Fin k₁, (y j).factorial) * (∏ i : Fin k₂, (w i).factorial)) *
          (Nat.multinomial Finset.univ y * Nat.multinomial Finset.univ w) =
        n.factorial * (zs + u).factorial := by
    calc
      ((∏ j : Fin k₁, (y j).factorial) * (∏ i : Fin k₂, (w i).factorial)) *
          (Nat.multinomial Finset.univ y * Nat.multinomial Finset.univ w) =
          ((∏ j : Fin k₁, (y j).factorial) * Nat.multinomial Finset.univ y) *
            ((∏ i : Fin k₂, (w i).factorial) * Nat.multinomial Finset.univ w) := by ring
      _ = n.factorial * (zs + u).factorial := by rw [hspec_y, hspec_w]
  refine hLHS.trans ?_; symm; rw [hy_prod_fac, hw_prod_fac]
  calc
    ((∏ j ∈ I, (y j).factorial) * (∏ j ∈ Iᶜ, (y j).factorial) *
        (u.factorial * ∏ i ∈ Finset.univ.erase last, (z i).factorial)) *
        (Nat.multinomial Finset.univ z * (z last).choose u *
          Nat.multinomial I y * Nat.multinomial Iᶜ y) =
        ((∏ j ∈ I, (y j).factorial) * Nat.multinomial I y) *
          (((∏ j ∈ Iᶜ, (y j).factorial) * Nat.multinomial Iᶜ y) *
            u.factorial * (z last).choose u *
            (∏ i ∈ Finset.univ.erase last, (z i).factorial) *
            Nat.multinomial Finset.univ z) := by ring
    _ = (zs + u).factorial *
        (((z last - u).factorial * u.factorial * (z last).choose u) *
          (∏ i ∈ Finset.univ.erase last, (z i).factorial) *
          Nat.multinomial Finset.univ z) := by rw [hspec_I, hspec_Ic]
    _ = (zs + u).factorial *
        (((z last).factorial * ∏ i ∈ Finset.univ.erase last, (z i).factorial) *
          Nat.multinomial Finset.univ z) := by
      have hch : (z last - u).factorial * u.factorial * (z last).choose u = (z last).factorial := by
        linarith [hchoose]
      rw [hch, mul_assoc ((z last).factorial)]
    _ = n.factorial * (zs + u).factorial := by rw [← hz_prod_fac, hspec_z, mul_comm]

private lemma sum_piAntidiag_split_compl {k₁ : ℕ} (I : Finset (Fin k₁)) (n : ℕ)
    (F : (Fin k₁ → ℕ) → ℝ≥0) :
    ∑ y ∈ Finset.piAntidiag Finset.univ n, F y =
      ∑ m ∈ Finset.range (n + 1),
        ∑ y₁ ∈ Finset.piAntidiag I m,
          ∑ y₂ ∈ Finset.piAntidiag Iᶜ (n - m), F (y₁ + y₂) := by
  have hmaps : ∀ y ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k₁)) n,
      ∑ j ∈ I, y j ∈ Finset.range (n + 1) := by
    intro y hy
    rw [Finset.mem_piAntidiag] at hy
    have htot : ∑ j ∈ Iᶜ, y j + ∑ j ∈ I, y j = n := (Finset.sum_compl_add_sum I y).trans hy.1
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun y _ ↦ (fun j ↦ if j ∈ I then y j else 0, fun j ↦ if j ∈ Iᶜ then y j else 0))
    (fun p _ ↦ p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hy
    have htot : ∑ j ∈ Iᶜ, y j + ∑ j ∈ I, y j = n := (Finset.sum_compl_add_sum I y).trans hy.1.1
    simp only [Finset.mem_product, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun j hj ↦ ?_⟩, ⟨?_, fun j hj ↦ ?_⟩⟩
    · exact (Finset.sum_congr rfl fun j hj ↦ by simp [hj]).trans hy.2
    · by_contra hnot; simp [hnot] at hj
    · have hsc : ∑ j ∈ Iᶜ, (if j ∈ Iᶜ then y j else 0) = ∑ j ∈ Iᶜ, y j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      omega
    · by_contra hnot; simp [hnot] at hj
  · rintro ⟨y₁, y₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_piAntidiag] at hp
    rcases hp with ⟨⟨hy₁_sum, hy₁_supp⟩, ⟨hy₂_sum, hy₂_supp⟩⟩
    have h0I : ∑ j ∈ I, y₂ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      by_contra hne; exact Finset.mem_compl.mp (hy₂_supp j hne) hj
    have h0Ic : ∑ j ∈ Iᶜ, y₁ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      by_contra hne; exact Finset.mem_compl.mp hj (hy₁_supp j hne)
    simp only [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · change ∑ j, (y₁ j + y₂ j) = n
      rw [← Finset.sum_compl_add_sum I (fun j ↦ y₁ j + y₂ j),
        Finset.sum_add_distrib, Finset.sum_add_distrib, hy₁_sum, hy₂_sum, h0I, h0Ic]
      omega
    · change ∑ j ∈ I, (y₁ j + y₂ j) = m
      rw [Finset.sum_add_distrib, hy₁_sum, h0I, add_zero]
  · intro y _; ext j; by_cases hj : j ∈ I <;> simp [hj]
  · rintro ⟨y₁, y₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_piAntidiag] at hp
    rcases hp with ⟨⟨_, hy₁_supp⟩, ⟨_, hy₂_supp⟩⟩
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · by_cases hj : j ∈ I
      · have hz₂ : y₂ j = 0 := by by_contra hne; exact Finset.mem_compl.mp (hy₂_supp j hne) hj
        simp [hj, hz₂]
      · have hz₁ : y₁ j = 0 := by by_contra hne; exact hj (hy₁_supp j hne)
        simp [hj, hz₁]
    · by_cases hj : j ∈ Iᶜ
      · have hz₁ : y₁ j = 0 := by by_contra hne; exact Finset.mem_compl.mp hj (hy₁_supp j hne)
        simp [hj, hz₁]
      · have hz₂ : y₂ j = 0 := by by_contra hne; exact hj (hy₂_supp j hne)
        simp [hj, hz₂]
  · intro y _
    congr 1; ext j; by_cases hj : j ∈ I <;> simp [hj]

private lemma multinomialThinKernel_singleton_of_sum_eq {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) {n : ℕ}
    {y : Fin k₁ → ℕ} {z : Fin k₂ → ℕ} (hy : ∑ j, y j = n) (hz : ∑ i, z i = n) :
    multinomialThinKernel hk₂ I q y {z} =
      if ∑ i ∈ Finset.univ.erase (lastClassIdx hk₂), z i ≤ ∑ j ∈ I, y j then
        TauCeti.Probability.multinomialWeight q.weights
          (Function.update z (lastClassIdx hk₂)
            (∑ j ∈ I, y j - ∑ i ∈ Finset.univ.erase (lastClassIdx hk₂), z i))
      else 0 := by
  set last := lastClassIdx hk₂ with hlast_def
  set zs := ∑ i ∈ Finset.univ.erase last, z i with hzs_def
  have hy_split : ∑ j ∈ I, y j + ∑ j ∈ Iᶜ, y j = n := by
    rw [add_comm, Finset.sum_compl_add_sum, hy]
  have hz_split : z last + zs = n :=
    (Finset.add_sum_erase Finset.univ z (Finset.mem_univ last)).trans hz
  rw [multinomialThinKernel_apply, multinomialMeasure_map_singleton]
  split_ifs with hle
  · let w₀ : Fin k₂ → ℕ := Function.update z last (∑ j ∈ I, y j - zs)
    have hw₀_mem : w₀ ∈ Finset.piAntidiag Finset.univ (∑ j ∈ I, y j) := by
      rw [Finset.mem_piAntidiag]; refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      change ∑ i, w₀ i = ∑ j ∈ I, y j
      rw [← Finset.add_sum_erase Finset.univ w₀ (Finset.mem_univ last)]
      have herase : ∑ i ∈ Finset.univ.erase last, w₀ i = zs :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ z
      simp only [w₀, Function.update_self, herase]; omega
    have hw₀_rep : replenishLast hk₂ I y w₀ = z := by
      ext i; by_cases hi : i = last
      · subst hi; rw [hlast_def, replenishLast_last, ← hlast_def]
        simp only [w₀, Function.update_self]; omega
      · rw [replenishLast_of_ne hk₂ I y w₀ (hlast_def ▸ hi)]
        exact Function.update_of_ne hi _ z
    rw [Finset.sum_eq_single w₀]
    · simp [hw₀_rep, w₀]
    · intro w _ hne
      have hnot : replenishLast hk₂ I y w ≠ z := fun heq ↦
        hne (replenishLast_injective hk₂ I y (heq.trans hw₀_rep.symm))
      simp [hnot]
    · intro hnot; exact absurd hw₀_mem hnot
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hnot : replenishLast hk₂ I y w ≠ z := fun heq ↦ by
      have hlast := congr_fun heq last
      rw [hlast_def, replenishLast_last, ← hlast_def] at hlast; omega
    simp [hnot]

/-- **Multinomial sub-vector thinning on full $k_2$-tuples**: if $\mathbf{Y} \sim
\mathrm{Multinomial}(n, \mathbf{p})$
and $\mathbf{Z} \mid \mathbf{Y}$ is generated by `multinomialThinKernel hk₂ I q`, then
$\mathbf{Z} \sim \mathrm{Multinomial}(n, \mathbf{q}^*)$ with $\mathbf{q}^* =
\mathrm{thinnedSimplex}\, hk_2\, \mathbf{p}\, \mathcal{I}\, \mathbf{q}$. -/
theorem bind_multinomialMeasure_multinomialThinKernel {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin k₁)) (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    (TauCeti.Probability.multinomialMeasure n p).bind (multinomialThinKernel hk₂ I q) =
      TauCeti.Probability.multinomialMeasure n (thinnedSimplex hk₂ p I q) := by
  rw [Measure.ext_iff_singleton]; intro z
  rw [Measure.bind_apply (measurableSet_singleton z) Measurable.of_discrete.aemeasurable,
    lintegral_multinomialMeasure, TauCeti.Probability.multinomialMeasure_singleton]
  by_cases hz : ∑ i : Fin k₂, z i = n
  · simp only [hz, ↓reduceIte]
    set last := lastClassIdx hk₂ with hlast_def
    set zs := ∑ i ∈ Finset.univ.erase last, z i with hzs_def
    have hz_split : zs + z last = n := by
      rw [add_comm]; exact (Finset.add_sum_erase Finset.univ z (Finset.mem_univ last)).trans hz
    let termNN : (Fin k₁ → ℕ) → ℝ≥0 := fun y ↦
      if zs ≤ ∑ j ∈ I, y j then
        (Nat.multinomial Finset.univ z : ℝ≥0) * ((z last).choose (∑ j ∈ I, y j - zs) : ℝ≥0) *
          (Nat.multinomial I y : ℝ≥0) * (Nat.multinomial Iᶜ y : ℝ≥0) *
          (∏ j ∈ I, p.weights j ^ y j) * (∏ j ∈ Iᶜ, p.weights j ^ y j) *
          (q.weights last ^ (∑ j ∈ I, y j - zs)) * (∏ i ∈ Finset.univ.erase last, q.weights i ^ z i)
      else 0
    have hcongr :
        (∑ y ∈ Finset.piAntidiag Finset.univ n,
            TauCeti.Probability.multinomialWeight p.weights y *
              multinomialThinKernel hk₂ I q y {z}) =
          ((∑ y ∈ Finset.piAntidiag Finset.univ n, termNN y : ℝ≥0) : ℝ≥0∞) := by
      push_cast; refine Finset.sum_congr rfl fun y hy_mem ↦ ?_
      have hy : ∑ j, y j = n := (Finset.mem_piAntidiag.mp hy_mem).1
      rw [multinomialThinKernel_singleton_of_sum_eq hk₂ I q hy hz, ← hlast_def, ← hzs_def]
      dsimp only [termNN]; split_ifs with hle
      · rw [TauCeti.Probability.multinomialWeight_def, TauCeti.Probability.multinomialWeight_def]
        let u := ∑ j ∈ I, y j - zs
        let w : Fin k₂ → ℕ := Function.update z last u
        have hcoef' :
            (Nat.multinomial Finset.univ y : ℝ≥0∞) * (Nat.multinomial Finset.univ w : ℝ≥0∞) =
              (Nat.multinomial Finset.univ z : ℝ≥0∞) * ((z last).choose u : ℝ≥0∞) *
                (Nat.multinomial I y : ℝ≥0∞) * (Nat.multinomial Iᶜ y : ℝ≥0∞) := by
          exact_mod_cast multinomial_mul_multinomial_update_eq hk₂ I hy hz hle
        have hp_prod : ∏ j : Fin k₁, (p.weights j : ℝ≥0∞) ^ y j =
            (∏ j ∈ I, (p.weights j : ℝ≥0∞) ^ y j) * (∏ j ∈ Iᶜ, (p.weights j : ℝ≥0∞) ^ y j) := by
          rw [mul_comm, Finset.prod_compl_mul_prod]
        have hq_prod : ∏ i : Fin k₂, (q.weights i : ℝ≥0∞) ^ w i =
            (q.weights last : ℝ≥0∞) ^ u *
              ∏ i ∈ Finset.univ.erase last, (q.weights i : ℝ≥0∞) ^ z i := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i ↦ (q.weights i : ℝ≥0∞) ^ w i) (Finset.mem_univ last)]
          exact congrArg₂ (· * ·) (by simp [w]) (Finset.prod_congr rfl fun i hi ↦ by
            simp [w, Function.update_of_ne (Finset.ne_of_mem_erase hi)])
        change (Nat.multinomial Finset.univ y : ℝ≥0∞) * (∏ j : Fin k₁, (p.weights j : ℝ≥0∞) ^ y j) *
            ((Nat.multinomial Finset.univ w : ℝ≥0∞) *
              (∏ i : Fin k₂, (q.weights i : ℝ≥0∞) ^ w i)) = _
        rw [hp_prod, hq_prod]
        calc
          (Nat.multinomial Finset.univ y : ℝ≥0∞) *
              ((∏ j ∈ I, (p.weights j : ℝ≥0∞) ^ y j) * (∏ j ∈ Iᶜ, (p.weights j : ℝ≥0∞) ^ y j)) *
              ((Nat.multinomial Finset.univ w : ℝ≥0∞) * ((q.weights last : ℝ≥0∞) ^ u *
                ∏ i ∈ Finset.univ.erase last, (q.weights i : ℝ≥0∞) ^ z i)) =
              ((Nat.multinomial Finset.univ y : ℝ≥0∞) * (Nat.multinomial Finset.univ w : ℝ≥0∞)) *
                (∏ j ∈ I, (p.weights j : ℝ≥0∞) ^ y j) * (∏ j ∈ Iᶜ, (p.weights j : ℝ≥0∞) ^ y j) *
                (q.weights last : ℝ≥0∞) ^ u *
                (∏ i ∈ Finset.univ.erase last, (q.weights i : ℝ≥0∞) ^ z i) := by ring
          _ = _ := by rw [hcoef']; push_cast; ring
      · simp
    rw [hcongr, TauCeti.Probability.multinomialWeight_def]
    have hRHS_cast :
        (Nat.multinomial Finset.univ z : ℝ≥0∞) *
            (∏ i : Fin k₂, ((thinnedSimplex hk₂ p I q).weights i : ℝ≥0∞) ^ z i) =
          (((Nat.multinomial Finset.univ z : ℝ≥0) *
              ∏ i : Fin k₂, (thinnedSimplex hk₂ p I q).weights i ^ z i : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hRHS_cast]; congr 1
    have hn_range : n + 1 = zs + (z last + 1) := by omega
    rw [sum_piAntidiag_split_compl I n termNN, hn_range, Finset.sum_range_add]
    have hlow_zero :
        (∑ m ∈ Finset.range zs, ∑ y₁ ∈ Finset.piAntidiag I m,
            ∑ y₂ ∈ Finset.piAntidiag Iᶜ (n - m), termNN (y₁ + y₂)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun y₁ hy₁ ↦
        Finset.sum_eq_zero fun y₂ hy₂ ↦ ?_
      rw [Finset.mem_range] at hm; rw [Finset.mem_piAntidiag] at hy₁ hy₂
      have h0 : ∑ j ∈ I, y₂ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        by_contra hne; exact Finset.mem_compl.mp (hy₂.2 j hne) hj
      have hsumI : ∑ j ∈ I, (y₁ + y₂) j = m := by
        change ∑ j ∈ I, (y₁ j + y₂ j) = m; rw [Finset.sum_add_distrib, hy₁.1, h0, add_zero]
      dsimp only [termNN]; split_ifs <;> [omega; rfl]
    rw [hlow_zero, zero_add]
    let pI : ℝ≥0 := ∑ j ∈ I, p.weights j
    let pIc : ℝ≥0 := ∑ j ∈ Iᶜ, p.weights j
    have hinner : ∀ u ∈ Finset.range (z last + 1),
        (∑ y₁ ∈ Finset.piAntidiag I (zs + u),
            ∑ y₂ ∈ Finset.piAntidiag Iᶜ (n - (zs + u)), termNN (y₁ + y₂)) =
          (Nat.multinomial Finset.univ z : ℝ≥0) *
            (pI ^ zs * ∏ i ∈ Finset.univ.erase last, q.weights i ^ z i) *
            (((pI * q.weights last) ^ u) * (pIc ^ (z last - u)) * ((z last).choose u : ℝ≥0)) := by
      intro u hu; rw [Finset.mem_range] at hu
      have hsub_n : n - (zs + u) = z last - u := by omega
      rw [hsub_n]
      have hterm_eq : ∀ y₁ ∈ Finset.piAntidiag I (zs + u),
          ∀ y₂ ∈ Finset.piAntidiag Iᶜ (z last - u), termNN (y₁ + y₂) =
            (Nat.multinomial Finset.univ z : ℝ≥0) * ((z last).choose u : ℝ≥0) *
              (q.weights last ^ u) * (∏ i ∈ Finset.univ.erase last, q.weights i ^ z i) *
              ((Nat.multinomial I y₁ : ℝ≥0) * ∏ j ∈ I, p.weights j ^ y₁ j) *
              ((Nat.multinomial Iᶜ y₂ : ℝ≥0) * ∏ j ∈ Iᶜ, p.weights j ^ y₂ j) := by
        intro y₁ hy₁ y₂ hy₂; rw [Finset.mem_piAntidiag] at hy₁ hy₂
        have h_eqI : ∀ j ∈ I, (y₁ + y₂) j = y₁ j := fun j hj ↦ by
          have hz₂ : y₂ j = 0 := by by_contra hne; exact Finset.mem_compl.mp (hy₂.2 j hne) hj
          simp [hz₂]
        have h_eqIc : ∀ j ∈ Iᶜ, (y₁ + y₂) j = y₂ j := fun j hj ↦ by
          have hz₁ : y₁ j = 0 := by by_contra hne; exact Finset.mem_compl.mp hj (hy₁.2 j hne)
          simp [hz₁]
        have hsumI : ∑ j ∈ I, (y₁ + y₂) j = zs + u := (Finset.sum_congr rfl h_eqI).trans hy₁.1
        have hprodI : ∏ j ∈ I, p.weights j ^ (y₁ + y₂) j = ∏ j ∈ I, p.weights j ^ y₁ j :=
          Finset.prod_congr rfl fun j hj ↦ by rw [h_eqI j hj]
        have hprodIc : ∏ j ∈ Iᶜ, p.weights j ^ (y₁ + y₂) j = ∏ j ∈ Iᶜ, p.weights j ^ y₂ j :=
          Finset.prod_congr rfl fun j hj ↦ by rw [h_eqIc j hj]
        dsimp only [termNN]; split_ifs with hle_u
        · rw [hsumI, Nat.add_sub_cancel_left, Nat.multinomial_congr h_eqI,
            Nat.multinomial_congr h_eqIc, hprodI, hprodIc]; ring
        · exact absurd (hsumI ▸ Nat.le_add_right zs u) hle_u
      have hsum₁ : ∑ y₁ ∈ Finset.piAntidiag I (zs + u),
          ((Nat.multinomial I y₁ : ℝ≥0) * ∏ j ∈ I, p.weights j ^ y₁ j) = pI ^ (zs + u) :=
        (Finset.sum_pow_eq_sum_piAntidiag I p.weights (zs + u)).symm
      have hsum₂ : ∑ y₂ ∈ Finset.piAntidiag Iᶜ (z last - u),
          ((Nat.multinomial Iᶜ y₂ : ℝ≥0) * ∏ j ∈ Iᶜ, p.weights j ^ y₂ j) = pIc ^ (z last - u) :=
        (Finset.sum_pow_eq_sum_piAntidiag Iᶜ p.weights (z last - u)).symm
      calc
        (∑ y₁ ∈ Finset.piAntidiag I (zs + u),
            ∑ y₂ ∈ Finset.piAntidiag Iᶜ (z last - u), termNN (y₁ + y₂)) =
          ∑ y₁ ∈ Finset.piAntidiag I (zs + u),
            (((Nat.multinomial Finset.univ z : ℝ≥0) * ((z last).choose u : ℝ≥0) *
                (q.weights last ^ u) * (∏ i ∈ Finset.univ.erase last, q.weights i ^ z i) *
                ((Nat.multinomial I y₁ : ℝ≥0) * ∏ j ∈ I, p.weights j ^ y₁ j)) *
              ∑ y₂ ∈ Finset.piAntidiag Iᶜ (z last - u),
                ((Nat.multinomial Iᶜ y₂ : ℝ≥0) * ∏ j ∈ Iᶜ, p.weights j ^ y₂ j)) :=
          Finset.sum_congr rfl fun y₁ hy₁ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y₂ hy₂ ↦ hterm_eq y₁ hy₁ y₂ hy₂
        _ = ((Nat.multinomial Finset.univ z : ℝ≥0) * ((z last).choose u : ℝ≥0) *
              (q.weights last ^ u) * (∏ i ∈ Finset.univ.erase last, q.weights i ^ z i)) *
            (∑ y₁ ∈ Finset.piAntidiag I (zs + u),
              ((Nat.multinomial I y₁ : ℝ≥0) * ∏ j ∈ I, p.weights j ^ y₁ j)) *
            (pIc ^ (z last - u)) := by simp_rw [hsum₂, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by rw [hsum₁, pow_add, mul_pow]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← add_pow]
    have hlast_wt : pI * q.weights last + pIc = (thinnedSimplex hk₂ p I q).weights last := by
      rw [add_comm, hlast_def, thinnedSimplex_weights_last_eq_compl_add]
    have herase_wt : pI ^ zs * ∏ i ∈ Finset.univ.erase last, q.weights i ^ z i =
        ∏ i ∈ Finset.univ.erase last, (thinnedSimplex hk₂ p I q).weights i ^ z i := by
      rw [hzs_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [← mul_pow,
          thinnedSimplex_weights_of_ne hk₂ p I q (hlast_def ▸ Finset.ne_of_mem_erase hi)]
    rw [hlast_wt, herase_wt, mul_assoc, mul_comm (∏ i ∈ Finset.univ.erase last, _),
      Finset.mul_prod_erase Finset.univ
        (fun i ↦ (thinnedSimplex hk₂ p I q).weights i ^ z i) (Finset.mem_univ last)]
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun y hy_mem ↦ ?_
    have hy : ∑ j, y j = n := (Finset.mem_piAntidiag.mp hy_mem).1
    have hzero : multinomialThinKernel hk₂ I q y {z} = 0 := by
      rw [multinomialThinKernel_apply, multinomialMeasure_map_singleton]
      refine Finset.sum_eq_zero fun w hw_mem ↦ ?_
      have hw : ∑ i, w i = ∑ j ∈ I, y j := (Finset.mem_piAntidiag.mp hw_mem).1
      have hnot : replenishLast hk₂ I y w ≠ z := fun heq ↦
        hz (by rw [← heq, sum_replenishLast, hw, add_comm, Finset.sum_compl_add_sum, hy])
      simp [hnot]
    rw [hzero, mul_zero]

/-- **Kernel composition form of multinomial sub-vector thinning**: composing
`multinomialChannelKernel p` with
`multinomialThinKernel hk₂ I q` yields `multinomialChannelKernel (thinnedSimplex hk₂ p I q)`. -/
@[simp]
theorem multinomialThinKernel_comp_multinomialChannelKernel {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (p : StdSimplex ℝ≥0 (Fin k₁)) (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    multinomialThinKernel hk₂ I q ∘ₖ multinomialChannelKernel p =
      multinomialChannelKernel (thinnedSimplex hk₂ p I q) := by
  ext n : 1
  rw [Kernel.comp_apply, multinomialChannelKernel_apply, multinomialChannelKernel_apply]
  exact bind_multinomialMeasure_multinomialThinKernel hk₂ n p I q

/-- **Unreplenished $(k_2 - 1)$-prefix marginal form of multinomial sub-vector thinning**: on
the first $k_2 - 1$ coordinates, drawing
$\mathbf{Z} \mid \mathbf{Y} \sim \mathrm{Multinomial}(\sum_{j \in \mathcal{I}} Y_j, \mathbf{q})$
without last-class replenishment has the exact same $(k_2 - 1)$-prefix marginal as
$\mathrm{Multinomial}(n, \mathbf{q}^*)$. -/
theorem bind_multinomialMeasure_map_prefixProj {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (n : ℕ)
    (p : StdSimplex ℝ≥0 (Fin k₁)) (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    ((TauCeti.Probability.multinomialMeasure n p).bind
        (fun y ↦ TauCeti.Probability.multinomialMeasure (∑ j ∈ I, y j) q)).map
        (prefixProj hk₂) =
      (TauCeti.Probability.multinomialMeasure n (thinnedSimplex hk₂ p I q)).map
        (prefixProj hk₂) := by
  rw [← bind_multinomialMeasure_multinomialThinKernel hk₂ n p I q]; ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs,
    Measure.bind_apply (hs.preimage Measurable.of_discrete) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (hs.preimage Measurable.of_discrete) Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hmap := congrArg (fun μ ↦ μ s) (map_prefixProj_multinomialThinKernel hk₂ I q y)
  simpa [Measure.map_apply Measurable.of_discrete hs] using hmap.symm

/-- The uniform 2-class probability vector $(1/2, 1/2) \in \Delta_1$. -/
noncomputable def uniformBinarySimplex : StdSimplex ℝ≥0 (Fin 2) :=
  mkStdSimplex (fun _ ↦ (2⁻¹ : ℝ≥0)) (by simp)

@[simp]
theorem uniformBinarySimplex_weights (i : Fin 2) :
    uniformBinarySimplex.weights i = (2⁻¹ : ℝ≥0) := by simp [uniformBinarySimplex]

/-- **Counterexample to the unreplenished full-$k_2$-tuple reading of
`\label{lemma:multinom_conditional}`**: for $n = 1$, $k_1 = k_2 = 2$, $\mathbf{p} = \mathbf{q} =
(1/2, 1/2)$, and $\mathcal{I} = \{0\} \subsetneq \{0, 1\}$, the unreplenished conditional
multinomial bind puts positive mass $1/2$ on $(0, 0)$ whereas
$\mathrm{Multinomial}(1, \mathbf{q}^*)$ puts mass $0$ on $(0, 0)$. -/
theorem not_bind_multinomialMeasure_unreplenished_eq :
    (TauCeti.Probability.multinomialMeasure 1 uniformBinarySimplex).bind
        (fun y ↦ TauCeti.Probability.multinomialMeasure
          (∑ j ∈ ({0} : Finset (Fin 2)), y j) uniformBinarySimplex) ≠
      TauCeti.Probability.multinomialMeasure 1
        (thinnedSimplex (Nat.le_succ 1) uniformBinarySimplex ({0} : Finset (Fin 2))
          uniformBinarySimplex) := by
  intro heq
  have h0 := congrArg (fun μ : Measure (Fin 2 → ℕ) ↦ μ {(0 : Fin 2 → ℕ)}) heq
  have hRHS :
      TauCeti.Probability.multinomialMeasure 1
        (thinnedSimplex (Nat.le_succ 1) uniformBinarySimplex ({0} : Finset (Fin 2))
          uniformBinarySimplex) {(0 : Fin 2 → ℕ)} = 0 := by
    rw [TauCeti.Probability.multinomialMeasure_singleton]; simp
  have hLHS_ne :
      ((TauCeti.Probability.multinomialMeasure 1 uniformBinarySimplex).bind
        (fun y ↦ TauCeti.Probability.multinomialMeasure
          (∑ j ∈ ({0} : Finset (Fin 2)), y j) uniformBinarySimplex)) {(0 : Fin 2 → ℕ)} ≠ 0 := by
    rw [Measure.bind_apply (measurableSet_singleton _) Measurable.of_discrete.aemeasurable,
      lintegral_multinomialMeasure]
    let y₁ : Fin 2 → ℕ := Pi.single 1 1
    have hy₁_mem : y₁ ∈ Finset.piAntidiag Finset.univ 1 := by
      rw [Finset.mem_piAntidiag]
      exact ⟨by simp [y₁], fun _ _ ↦ Finset.mem_univ _⟩
    have hterm_pos :
        0 < TauCeti.Probability.multinomialWeight uniformBinarySimplex.weights y₁ *
          TauCeti.Probability.multinomialMeasure
            (∑ j ∈ ({0} : Finset (Fin 2)), y₁ j) uniformBinarySimplex {(0 : Fin 2 → ℕ)} := by
      have hw_ne : TauCeti.Probability.multinomialWeight uniformBinarySimplex.weights y₁ ≠ 0 := by
        rw [TauCeti.Probability.multinomialWeight_ne_zero_iff]; intro i _; simp
      have hsum0 : ∑ j ∈ ({0} : Finset (Fin 2)), y₁ j = 0 := by simp [y₁]
      rw [hsum0, TauCeti.Probability.multinomialMeasure_zero,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [pos_iff_ne_zero, hw_ne]
    exact ne_of_gt (lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun y ↦ TauCeti.Probability.multinomialWeight uniformBinarySimplex.weights y *
          TauCeti.Probability.multinomialMeasure
            (∑ j ∈ ({0} : Finset (Fin 2)), y j) uniformBinarySimplex {(0 : Fin 2 → ℕ)})
        hy₁_mem))
  exact hLHS_ne (h0.trans hRHS)

end MultinomialThinning

end Papers.arxiv_2305_07013
