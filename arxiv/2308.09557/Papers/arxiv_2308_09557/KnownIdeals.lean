module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.FubiniProducts

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Pairing

/-!
# Section 5.3 of `arXiv:2308.09557v1`: Known Ideals, Solecki's Ideal, and Separations

This module formalizes Section 5.3 (`paper.tex:1706-1780`) of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`):

1. **Unconditional evaluations for $\mathfrak{b}_s(\mathcal{I}_{1/n}) = \mathfrak{b}$ and
   $\mathfrak{b}_s(\mathcal{I}_d) = \mathfrak{b}$** (`bSubSOne_summableIdeal_eq_boundingNumber`,
   `bSubSOne_asymptoticDensityIdeal_eq_boundingNumber`): proved directly under standard Lean
   axioms (`propext`, `Classical.choice`, `Quot.sound`) via Theorem 7.3(3a) and Vojtáš bounds.
2. **Solecki's ideal $\mathcal{S}$** (`addOmegaOne_soleckiIdeal_eq_aleph_one`,
   `bSubSOne_soleckiIdeal_eq_aleph_one`, `bSigmaOne_soleckiIdeal_eq_aleph_one`): proved under
   standard Lean axioms using clopen half-measure witnesses on `ℕ → Bool`.
3. **Theorem 5.13 (`thm:value-of-bsigma-bs-add-omega-for-known-ideals`, `paper.tex:1712-1768`)**:
   individual evaluations `thm_known_ideals_finite`, `thm_known_ideals_finite_fubiniProd_bot`,
   `thm_known_ideals_density`, `thm_known_ideals_summable`,
   `thm_known_ideals_finite_fubiniProd_finite`, `thm_known_ideals_bot_fubiniProd_finite`,
   `thm_known_ideals_soleckiIdeal`, and the bundled statement
   `thm_value_of_bsigma_bs_add_omega_for_known_ideals`. Items (1), (2), (5), (6), and (7) depend
   only on standard Lean axioms; items (3) and (4) use the Bartoszyński--Hrušák pillars
   `Order.Ideal.hrusak_addStar_asymptoticDensityIdeal_eq_addLebesgueNull` and
   `Order.Ideal.bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull`.
4. **Concluding remarks and Example 5.14 (`paper.tex:1770-1778`)**:
   - `not_isPIdeal_finite_fubiniProd_bot` and `remark_zfc_bSigmaOne_eq_bSubSOne_lt_addOmegaOne`
     (standard Lean axioms): $\mathfrak{b}_\sigma(\mathcal{I}) = \mathfrak{b}_s(\mathcal{I}) <
     \mathrm{add}_\omega(\mathcal{I})$ for both a $P$-ideal ($\mathrm{Fin}$) and a non-$P$-ideal
     ($\mathrm{Fin} \otimes \{\emptyset\}$).
   - `remark_addNullLtBounding_bSigmaOne_eq_addOmegaOne_lt_bSubSOne` (under
     `Cardinal.addLebesgueNull < Cardinal.boundingNumber` and Bartoszyński--Hrušák):
     $\mathfrak{b}_\sigma(\mathcal{I}) = \mathrm{add}_\omega(\mathcal{I}) <
     \mathfrak{b}_s(\mathcal{I})$ for the $P$-ideals $\mathcal{I}_d$ and $\mathcal{I}_{1/n}$.
   - `exm_finite_fubiniProd_soleckiIdeal` (standard Lean axioms): for the non-$P$-ideal
     $\mathrm{Fin} \otimes \mathcal{S}$, $\mathfrak{b}_\sigma = \mathrm{add}_\omega = \aleph_1$
     and $\mathfrak{b}_s = \mathfrak{b}$, yielding $\mathfrak{b}_\sigma = \mathrm{add}_\omega <
     \mathfrak{b}_s$ when `Cardinal.aleph 1 < Cardinal.boundingNumber`.

## Main declarations

- `not_isPIdeal_finite_fubiniProd_bot`
- `bSubSOne_summableIdeal_eq_boundingNumber`, `bSubSOne_asymptoticDensityIdeal_eq_boundingNumber`
- `addOmegaOne_soleckiIdeal_eq_aleph_one`, `bSubSOne_soleckiIdeal_eq_aleph_one`,
  `bSigmaOne_soleckiIdeal_eq_aleph_one`
- `thm_known_ideals_finite`, `thm_known_ideals_finite_fubiniProd_bot`,
  `thm_known_ideals_density`, `thm_known_ideals_summable`,
  `thm_known_ideals_finite_fubiniProd_finite`, `thm_known_ideals_bot_fubiniProd_finite`,
  `thm_known_ideals_soleckiIdeal`, `thm_value_of_bsigma_bs_add_omega_for_known_ideals`
- `remark_zfc_bSigmaOne_eq_bSubSOne_lt_addOmegaOne`,
  `remark_addNullLtBounding_bSigmaOne_eq_addOmegaOne_lt_bSubSOne`,
  `exm_finite_fubiniProd_soleckiIdeal`

(All declarations live in `Papers.arxiv_2308_09557`.)

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 5.3
(`paper.tex:1706-1780`).
-/

public section

namespace Papers.arxiv_2308_09557

open Filter Function MeasureTheory Order PaperLib ProbabilityTheory Set
open scoped Cardinal ENNReal

/-! ### 1. Internal Harmonic, Density, Fubini-Equiv, and Cantor Witness Helpers -/

section Helpers

private noncomputable def harmW (n : ℕ) : ℝ := (1 : ℝ) / ((n : ℝ) + 1)

private lemma harmW_nonneg (n : ℕ) : 0 ≤ harmW n := by
  dsimp only [harmW]
  positivity

private lemma summable_tail_bound_of_mem_summableIdeal {A : Set ℕ}
    (hA : A ∈ Order.Ideal.harmonicSummableIdeal) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, ∑ n ∈ s, (A ∩ Set.Ici N).indicator harmW n ≤ ε := by
  let f : ℕ → ℝ := fun n ↦ A.indicator harmW n
  have hf_sum : Summable f := Order.Ideal.mem_harmonicSummableIdeal_iff.mp hA
  have hgt : (∑' n, f n) - ε < ∑' n, f n := sub_lt_self _ hε
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hf_sum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hgt))
  refine ⟨N, fun s ↦ ?_⟩
  let s' := s.filter (N ≤ ·)
  have hdisj : Disjoint (Finset.range N) s' := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    have h1 := Finset.mem_range.mp hk₁
    have h2 := (Finset.mem_filter.mp hk₂).2
    omega
  have hle : (∑ n ∈ Finset.range N, f n) + ∑ n ∈ s', f n ≤ ∑' n, f n := by
    rw [← Finset.sum_union hdisj]
    exact hf_sum.sum_le_tsum _ fun n _ ↦ indicator_nonneg (fun i _ ↦ harmW_nonneg i) n
  have heq : ∑ n ∈ s, (A ∩ Set.Ici N).indicator harmW n = ∑ n ∈ s', f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hnN : N ≤ n <;> by_cases hnA : n ∈ A <;> simp [f, hnN, hnA]
  have hN0 := hN N le_rfl
  linarith

private lemma exists_harmW_block_ge_one (M : ℕ) :
    ∃ N : ℕ, M < N ∧ 1 ≤ ∑ n ∈ Finset.Ico M N, harmW n := by
  by_contra hnone
  push Not at hnone
  have hbound : ∀ s : Finset ℕ, ∑ n ∈ s, harmW n ≤ (∑ n ∈ Finset.range M, harmW n) + 1 := by
    intro s
    let K : ℕ := max M (s.sup id + 1)
    have hsub : s ⊆ Finset.range K := fun n hn ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hn)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
    have hle1 : ∑ n ∈ s, harmW n ≤ ∑ n ∈ Finset.range K, harmW n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ harmW_nonneg n
    have hsplit : Finset.range K = Finset.range M ∪ Finset.Ico M K := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M K) :=
      Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
        have h1 := Finset.mem_range.mp hn₁
        have h2 := (Finset.mem_Ico.mp hn₂).1
        omega
    have htail : ∑ n ∈ Finset.Ico M K, harmW n ≤ 1 := by
      rcases lt_or_ge M K with hlt | hge
      · exact (hnone K hlt).le
      · rw [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty]
        norm_num
    rw [hsplit, Finset.sum_union hdisj] at hle1
    linarith
  have hsum : Summable harmW := summable_of_sum_le harmW_nonneg hbound
  have hsum' : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    hsum.congr fun n ↦ by simp [harmW, one_div]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum')

private lemma exists_subset_cantor_card_aleph_one :
    ∃ Y : Set (ℕ → Bool), #Y = Cardinal.aleph 1 := by
  have hmk : #(Set.univ : Set (ℕ → Bool)) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_univ, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_bool, Cardinal.mk_denumerable ℕ, Cardinal.two_power_aleph0]
  obtain ⟨Y, _, hYcard⟩ :=
    Cardinal.le_mk_iff_exists_subset.mp (Cardinal.aleph_one_le_continuum.trans_eq hmk.symm)
  exact ⟨Y, hYcard⟩

private def cantTrunc (N : ℕ) (x : ℕ → Bool) : Fin N → Bool := fun i ↦ x i.1

private def finPrefixCylUnion {N : ℕ} (S : Finset (Fin N → Bool)) : Set (ℕ → Bool) :=
  ⋃ u ∈ S, PiNat.wordCylinder (List.ofFn u)

private lemma mem_finPrefixCylUnion_iff {N : ℕ} {S : Finset (Fin N → Bool)} {x : ℕ → Bool} :
    x ∈ finPrefixCylUnion S ↔ cantTrunc N x ∈ S := by
  simp only [finPrefixCylUnion, mem_iUnion, PiNat.mem_wordCylinder_iff, List.length_ofFn,
    List.getElem_ofFn, exists_prop]
  exact ⟨fun ⟨u, huS, hxu⟩ ↦ (funext fun i ↦ hxu i.1 i.2 : cantTrunc N x = u) ▸ huS,
    fun hxS ↦ ⟨cantTrunc N x, hxS, fun _ _ ↦ rfl⟩⟩

private lemma cantorUniformMeasure_finPrefixCylUnion {N : ℕ} (S : Finset (Fin N → Bool)) :
    MeasureTheory.cantorUniformMeasure (finPrefixCylUnion S) =
      (S.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ N := by
  have hdisj : (S : Set (Fin N → Bool)).PairwiseDisjoint
      fun u ↦ PiNat.wordCylinder (List.ofFn u) := fun u _ v _ huv ↦
    disjoint_left.mpr fun x hxu hxv ↦ huv <| funext fun i ↦ by
      simpa using (PiNat.mem_wordCylinder_iff.mp hxu i.1 (by simp)).symm.trans
        (PiNat.mem_wordCylinder_iff.mp hxv i.1 (by simp))
  rw [finPrefixCylUnion,
    measure_biUnion_finset hdisj fun u _ ↦ PiNat.measurableSet_wordCylinder (List.ofFn u)]
  simp [MeasureTheory.cantorUniformMeasure_wordCylinder]

private noncomputable def mkSoleckiOmega {M : ℕ} (S : Finset (Fin (M + 1) → Bool))
    (hcard : S.card = 2 ^ M) : Order.Ideal.soleckiOmega :=
  ⟨finPrefixCylUnion S,
    S.finite_toSet.isClopen_biUnion fun u _ ↦ PiNat.isClopen_wordCylinder (List.ofFn u), by
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [cantorUniformMeasure_finPrefixCylUnion, hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
      ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]⟩

private lemma exists_soleckiOmega_mem_notMem_finset (y : ℕ → Bool) (Bad : Finset (ℕ → Bool))
    (hy : y ∉ Bad) :
    ∃ A : Order.Ideal.soleckiOmega, y ∈ A.1 ∧ ∀ u ∈ Bad, u ∉ A.1 := by
  classical
  have hne_diff : ∀ u : Bad, ∃ k : ℕ, u.1 k ≠ y k := fun u ↦
    Function.ne_iff.mp fun h ↦ hy (h ▸ u.2)
  choose k hk using hne_diff
  let M : ℕ := max (Finset.univ.sup k + 1) (Bad.card + 1)
  let badTrunc : Finset (Fin (M + 1) → Bool) := Bad.image (cantTrunc (M + 1))
  have hy_not_bad : cantTrunc (M + 1) y ∉ badTrunc := by
    intro hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    have hku_lt : k ⟨u, hu⟩ < M + 1 :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ (⟨u, hu⟩ : Bad))))
        (le_trans (le_max_left _ _) (Nat.le_succ M))
    have hdiff : cantTrunc (M + 1) u ⟨k ⟨u, hu⟩, hku_lt⟩ ≠
        cantTrunc (M + 1) y ⟨k ⟨u, hu⟩, hku_lt⟩ := hk ⟨u, hu⟩
    exact hdiff (congrFun heq ⟨k ⟨u, hu⟩, hku_lt⟩)
  let forbid : Finset (Fin (M + 1) → Bool) := insert (cantTrunc (M + 1) y) badTrunc
  have hrem : 2 ^ M - 1 ≤ (Finset.univ \ forbid).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, pow_succ]
    have hc1 : forbid.card ≤ badTrunc.card + 1 := Finset.card_insert_le _ _
    have hc2 : badTrunc.card ≤ Bad.card := Finset.card_image_le
    have hc3 : Bad.card + 1 ≤ M := le_max_right _ _
    have hc4 : M < 2 ^ M := Nat.lt_two_pow_self
    omega
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hrem
  let S : Finset (Fin (M + 1) → Bool) := insert (cantTrunc (M + 1) y) S₀
  have hy_not_S₀ : cantTrunc (M + 1) y ∉ S₀ := fun hm ↦
    (Finset.mem_sdiff.mp (hS₀sub hm)).2 (Finset.mem_insert_self _ _)
  have hScard : S.card = 2 ^ M := by
    rw [Finset.card_insert_of_notMem hy_not_S₀, hS₀card]
    have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    omega
  refine ⟨mkSoleckiOmega S hScard, ?_, fun u hu huA ↦ ?_⟩
  · exact mem_finPrefixCylUnion_iff.mpr (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.mp (mem_finPrefixCylUnion_iff.mp huA) with heq | huS₀
    · exact hy_not_bad (heq ▸ Finset.mem_image_of_mem _ hu)
    · exact (Finset.mem_sdiff.mp (hS₀sub huS₀)).2
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))

private lemma fubiniProd_mapEquiv {α₁ β₁ α₂ β₂ : Type*} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂)
    (I : Order.Ideal (Set α₁)) (J : Order.Ideal (Set α₂)) :
    Order.Ideal.fubiniProd (I.mapEquiv e₁) (J.mapEquiv e₂) =
      (Order.Ideal.fubiniProd I J).mapEquiv (Equiv.prodCongr e₁ e₂) := by
  ext A
  simp only [SetLike.mem_coe, Order.Ideal.mem_fubiniProd_iff, Order.Ideal.mem_mapEquiv_iff]
  have hset : e₁ ⁻¹' {y : β₁ | e₂ ⁻¹' (Prod.mk y ⁻¹' A) ∉ J} =
      {x : α₁ | Prod.mk x ⁻¹' (Equiv.prodCongr e₁ e₂ ⁻¹' A) ∉ J} := by
    ext x
    have hpre : e₂ ⁻¹' (Prod.mk (e₁ x) ⁻¹' A) =
        Prod.mk x ⁻¹' (Equiv.prodCongr e₁ e₂ ⁻¹' A) := by
      ext z
      rfl
    simp [hpre]
  rw [hset]

private lemma soleckiOmega_equiv_nat : Nonempty (Order.Ideal.soleckiOmega ≃ ℕ) := by
  have henc : Encodable Order.Ideal.soleckiOmega := Encodable.ofCountable _
  let _ : Denumerable Order.Ideal.soleckiOmega := Denumerable.ofEncodableOfInfinite _
  exact ⟨Denumerable.eqv Order.Ideal.soleckiOmega⟩

end Helpers

/-! ### 2. Unconditional Evaluations of $\mathfrak{b}_s$ for $\mathcal{I}_{1/n}$ and
$\mathcal{I}_d$ -/

section SummableAndDensityBSubSOne

/-- Under standard Lean axioms, $\mathfrak{b}_s(\mathcal{I}_{1/n}) = \mathfrak{b}$ for the
harmonic summable ideal `Order.Ideal.harmonicSummableIdeal`. -/
theorem bSubSOne_summableIdeal_eq_boundingNumber :
    bSubSOne Order.Ideal.harmonicSummableIdeal =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  classical
  let I := Order.Ideal.harmonicSummableIdeal
  have hIfree : I.IsFree := Order.Ideal.isFree_harmonicSummableIdeal
  rw [bSubSOne_def, thm_bSubS_eq_vojtasB_ge I I I]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱunb, hℱcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
    let nextBlock : ℕ → ℕ := fun M ↦ Nat.find (exists_harmW_block_ge_one M)
    have hnext_gt : ∀ M : ℕ, M < nextBlock M := fun M ↦
      (Nat.find_spec (exists_harmW_block_ge_one M)).1
    have hnext_sum : ∀ M : ℕ, 1 ≤ ∑ n ∈ Finset.Ico M (nextBlock M), harmW n := fun M ↦
      (Nat.find_spec (exists_harmW_block_ge_one M)).2
    let a : (ℕ → ℕ) → ℕ → ℕ := fun f ↦
      Nat.rec 0 fun r prev ↦ nextBlock (max prev (f r))
    have ha_mono : ∀ f : ℕ → ℕ, StrictMono (a f) := fun f ↦
      strictMono_nat_of_lt_succ fun r ↦
        lt_of_le_of_lt (le_max_left _ _) (hnext_gt (max (a f r) (f r)))
    have hf_le_a : ∀ (f : ℕ → ℕ) (r : ℕ), f r ≤ a f (r + 1) := fun f r ↦
      (le_max_right (a f r) (f r)).trans (hnext_gt (max (a f r) (f r))).le
    have ha_block_sum : ∀ (f : ℕ → ℕ) (r : ℕ),
        1 ≤ ∑ n ∈ Finset.Ico (a f r) (a f (r + 1)), harmW n := fun f r ↦ by
      let m := max (a f r) (f r)
      have hsub : Finset.Ico m (nextBlock m) ⊆ Finset.Ico (a f r) (a f (r + 1)) := by
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact Finset.mem_Ico.mpr ⟨(le_max_left _ _).trans h1, h2⟩
      exact (hnext_sum m).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ harmW_nonneg n)
    have hex_x : ∀ (f : ℕ → ℕ) (n : ℕ), ∃ r : ℕ, n < a f (r + 1) := fun f n ↦
      ⟨n, lt_of_le_of_lt ((ha_mono f).id_le n) (ha_mono f (Nat.lt_succ_self n))⟩
    let x : (ℕ → ℕ) → ℕ → ℕ := fun f n ↦ Nat.find (hex_x f n)
    have hx_dSet : ∀ f : ℕ → ℕ, x f ∈ dSet I := fun f ↦ by
      rw [mem_dSet_iff]
      intro r
      refine Order.Ideal.finite_le_harmonicSummableIdeal (Order.Ideal.mem_finite.mpr ?_)
      exact (Set.finite_lt_nat (a f (r + 1))).subset fun n hn ↦ by
        simp only [mem_preimage, mem_singleton_iff] at hn
        exact hn ▸ Nat.find_spec (hex_x f n)
    have hx_on_block : ∀ (f : ℕ → ℕ) (r n : ℕ),
        a f r ≤ n → n < a f (r + 1) → x f n = r := fun f r n hlo hhi ↦ by
      have hle : x f n ≤ r := Nat.find_min' (hex_x f n) hhi
      have hge : r ≤ x f n := by
        by_contra! hlt
        have hlt_a : n < a f (x f n + 1) := Nat.find_spec (hex_x f n)
        have hmono : a f (x f n + 1) ≤ a f r := (ha_mono f).monotone hlt
        omega
      omega
    rw [vojtasB_def]
    refine (sInf_le (a := (#(x '' ℱ) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hℱcard))
    refine ⟨x '' ℱ, isVojtasUnbounded_iff.mpr ?_, rfl⟩
    rw [VojtasRel.restrict_dom, VojtasRel.restrict_ran, geIdealRel_dom, geIdealRel_ran,
      univ_inter]
    refine ⟨by rintro _ ⟨f, -, rfl⟩; exact hx_dSet f, fun y hy ↦ ?_⟩
    choose hy_bound hhy using fun k : ℕ ↦
      summable_tail_bound_of_mem_summableIdeal (mem_dSet_iff_sublevel.mp hy k)
        (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨f, hf, hfreq⟩ :=
      Topology.not_isEventuallyBoundedSeq_iff.mp hℱunb fun k ↦ hy_bound (k + 1)
    refine ⟨x f, ⟨f, hf, rfl⟩, ?_⟩
    rw [VojtasRel.restrict_rel, geIdealRel_rel]
    intro hmem
    obtain ⟨N₀, hN₀⟩ :=
      summable_tail_bound_of_mem_summableIdeal hmem (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨k, hkN₀, hk⟩ := Filter.frequently_atTop.mp hfreq N₀
    let S := Finset.Ico (a f (k + 1)) (a f (k + 2))
    have hS_ge_one : 1 ≤ ∑ n ∈ S, harmW n := ha_block_sum f (k + 1)
    have hS_split : ∑ n ∈ S, harmW n ≤
        (∑ n ∈ S, ({m : ℕ | y m ≤ k + 1} ∩ Set.Ici (hy_bound (k + 1))).indicator harmW n) +
          ∑ n ∈ S, {m : ℕ | x f m < y m}.indicator harmW n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
      have hxn : x f n = k + 1 := hx_on_block f (k + 1) n hlo hhi
      have hhy_le : hy_bound (k + 1) ≤ n :=
        le_trans (le_trans hk.le (hf_le_a f k)) hlo
      by_cases hyn : y n ≤ k + 1
      · have h1 : n ∈ {m : ℕ | y m ≤ k + 1} ∩ Set.Ici (hy_bound (k + 1)) := ⟨hyn, hhy_le⟩
        rw [indicator_of_mem h1]
        linarith [indicator_nonneg (fun m _ ↦ harmW_nonneg m) n (s := {m : ℕ | x f m < y m})]
      · have h2 : n ∈ {m : ℕ | x f m < y m} := by change x f n < y n; omega
        rw [indicator_of_mem h2]
        linarith [indicator_nonneg (fun m _ ↦ harmW_nonneg m) n
          (s := {m : ℕ | y m ≤ k + 1} ∩ Set.Ici (hy_bound (k + 1)))]
    have hS_y : ∑ n ∈ S, ({m : ℕ | y m ≤ k + 1} ∩ Set.Ici (hy_bound (k + 1))).indicator harmW n ≤
        1 / 2 := hhy (k + 1) S
    have hS_x : ∑ n ∈ S, {m : ℕ | x f m < y m}.indicator harmW n ≤ 1 / 4 := by
      have heq : ∑ n ∈ S, {m : ℕ | x f m < y m}.indicator harmW n =
          ∑ n ∈ S, ({m : ℕ | x f m < y m} ∩ Set.Ici N₀).indicator harmW n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlo : a f (k + 1) ≤ n := (Finset.mem_Ico.mp hn).1
        have hN₀n : N₀ ≤ n :=
          le_trans hkN₀ (le_trans (Nat.le_succ k) (le_trans ((ha_mono f).id_le (k + 1)) hlo))
        by_cases hmemn : n ∈ {m : ℕ | x f m < y m}
        · simp [hmemn, show n ∈ Set.Ici N₀ from hN₀n]
        · simp [hmemn]
      rw [heq]
      exact hN₀ S
    linarith
  · rw [vojtasB_def]
    refine le_sInf ?_
    rintro _ ⟨B, hB, rfl⟩
    rw [WithTop.coe_le_coe]
    by_contra! hlt
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter] at hB
    choose f hf_bound using fun (x : B) (k : ℕ) ↦
      summable_tail_bound_of_mem_summableIdeal
        (mem_dSet_iff_sublevel.mp (hB.1 x.2) k) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))
    have hfcard : #(Set.range f) < Cardinal.boundingNumber := Cardinal.mk_range_le.trans_lt hlt
    obtain ⟨h, hh⟩ := Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hfcard)
    let g : ℕ → ℕ := Nat.rec 0 fun k prev ↦ max (prev + 1) (h k)
    have hg_mono : StrictMono g :=
      strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hh_le_g : ∀ k : ℕ, h k ≤ g (k + 1) := fun k ↦ le_max_right _ _
    have hex_y : ∀ n : ℕ, ∃ k : ℕ, n < g (k + 1) := fun n ↦
      ⟨n, lt_of_le_of_lt (hg_mono.id_le n) (hg_mono (Nat.lt_succ_self n))⟩
    let y : ℕ → ℕ := fun n ↦ Nat.find (hex_y n)
    have hy_dSet : y ∈ dSet I := by
      rw [mem_dSet_iff]
      intro k
      refine Order.Ideal.finite_le_harmonicSummableIdeal (Order.Ideal.mem_finite.mpr ?_)
      exact (Set.finite_lt_nat (g (k + 1))).subset fun n hn ↦ by
        simp only [mem_preimage, mem_singleton_iff] at hn
        exact hn ▸ Nat.find_spec (hex_y n)
    obtain ⟨x, hxB, hnot⟩ := hB.2 y hy_dSet
    rw [VojtasRel.restrict_rel, geIdealRel_rel] at hnot
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hh (f ⟨x, hxB⟩) ⟨⟨x, hxB⟩, rfl⟩)
    refine hnot (Order.Ideal.mem_harmonicSummableIdeal_iff.mpr ?_)
    refine summable_of_sum_le
      (c := (∑ n ∈ Finset.range (g (k₀ + 1)), harmW n) + 2)
      (fun n ↦ indicator_nonneg (fun i _ ↦ harmW_nonneg i) n) fun s ↦ ?_
    let s₁ := s.filter (· < g (k₀ + 1))
    let s₂ := s.filter (g (k₀ + 1) ≤ ·)
    have hs_split : ∑ n ∈ s, {m : ℕ | x m < y m}.indicator harmW n =
        (∑ n ∈ s₁, {m : ℕ | x m < y m}.indicator harmW n) +
          ∑ n ∈ s₂, {m : ℕ | x m < y m}.indicator harmW n := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· < g (k₀ + 1))]
      congr 2
      ext n
      simp [s₂, not_lt]
    have hs₁_le : ∑ n ∈ s₁, {m : ℕ | x m < y m}.indicator harmW n ≤
        ∑ n ∈ Finset.range (g (k₀ + 1)), harmW n := by
      have hs₁_sub : s₁ ⊆ Finset.range (g (k₀ + 1)) := fun n hn ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      calc ∑ n ∈ s₁, {m : ℕ | x m < y m}.indicator harmW n
          ≤ ∑ n ∈ s₁, harmW n := Finset.sum_le_sum fun n _ ↦ by
            by_cases hmem : n ∈ {m : ℕ | x m < y m}
            · simp [hmem]
            · simp [hmem, harmW_nonneg n]
        _ ≤ ∑ n ∈ Finset.range (g (k₀ + 1)), harmW n :=
            Finset.sum_le_sum_of_subset_of_nonneg hs₁_sub fun n _ _ ↦ harmW_nonneg n
    let M : ℕ := s.sup id + 1
    have hpt_s₂ : ∀ n ∈ s₂, {m : ℕ | x m < y m}.indicator harmW n ≤
        ∑ r ∈ Finset.range M,
          ({m : ℕ | x m ≤ r} ∩ Set.Ici (f ⟨x, hxB⟩ r)).indicator harmW n := by
      intro n hns₂
      by_cases hxy : x n < y n
      · have hn_ge : g (k₀ + 1) ≤ n := (Finset.mem_filter.mp hns₂).2
        have hyn_pos : 0 < y n := by
          by_contra! hy0
          have hy_eq0 : y n = 0 := Nat.eq_zero_of_le_zero hy0
          have hlt_g : n < g (y n + 1) := Nat.find_spec (hex_y n)
          rw [hy_eq0, zero_add] at hlt_g
          have hk₀_le : g 1 ≤ g (k₀ + 1) := hg_mono.monotone (Nat.succ_le_succ (Nat.zero_le k₀))
          omega
        let r := y n - 1
        have hr_ge : k₀ ≤ r := by
          by_contra! hr_lt
          have hlt_g : n < g (r + 1 + 1) := by
            simpa [r, Nat.sub_add_cancel hyn_pos] using Nat.find_spec (hex_y n)
          have hle_g : g (r + 1 + 1) ≤ g (k₀ + 1) :=
            hg_mono.monotone (show r + 1 + 1 ≤ k₀ + 1 by omega)
          omega
        have hr_lt_M : r < M := by
          have hy_le_n : y n ≤ n := Nat.find_min' (hex_y n)
            (lt_of_le_of_lt (hg_mono.id_le n) (hg_mono (Nat.lt_succ_self n)))
          have hn_sup : n ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hns₂).1
          dsimp only [M]
          omega
        have hgr_le_n : g (r + 1) ≤ n := by
          by_contra! hlt
          have hmin := Nat.find_min (hex_y n) (show r < y n by omega)
          exact hmin hlt
        have hf_le_n : f ⟨x, hxB⟩ r ≤ n :=
          le_trans (hk₀ r hr_ge) (le_trans (hh_le_g r) hgr_le_n)
        have hxn_le : x n ≤ r := by change x n < y n at hxy; omega
        have hmem_ind : n ∈ {m : ℕ | x m ≤ r} ∩ Set.Ici (f ⟨x, hxB⟩ r) := ⟨hxn_le, hf_le_n⟩
        rw [indicator_of_mem (show n ∈ {m : ℕ | x m < y m} from hxy)]
        refine le_trans (le_of_eq (indicator_of_mem hmem_ind harmW).symm) ?_
        exact Finset.single_le_sum
          (f := fun j ↦ ({m : ℕ | x m ≤ j} ∩ Set.Ici (f ⟨x, hxB⟩ j)).indicator harmW n)
          (fun j _ ↦ indicator_nonneg (fun m _ ↦ harmW_nonneg m) n)
          (Finset.mem_range.mpr hr_lt_M)
      · rw [indicator_of_notMem (show n ∉ {m : ℕ | x m < y m} from hxy)]
        exact Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun m _ ↦ harmW_nonneg m) n
    have hs₂_le : ∑ n ∈ s₂, {m : ℕ | x m < y m}.indicator harmW n ≤ 2 := by
      calc ∑ n ∈ s₂, {m : ℕ | x m < y m}.indicator harmW n
          ≤ ∑ n ∈ s₂, ∑ r ∈ Finset.range M,
              ({m : ℕ | x m ≤ r} ∩ Set.Ici (f ⟨x, hxB⟩ r)).indicator harmW n :=
            Finset.sum_le_sum hpt_s₂
        _ = ∑ r ∈ Finset.range M, ∑ n ∈ s₂,
              ({m : ℕ | x m ≤ r} ∩ Set.Ici (f ⟨x, hxB⟩ r)).indicator harmW n := Finset.sum_comm
        _ ≤ ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ (r + 1) :=
            Finset.sum_le_sum fun r _ ↦ hf_bound ⟨x, hxB⟩ r s₂
        _ ≤ ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ r := Finset.sum_le_sum fun r _ ↦ by
            rw [pow_succ]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
        _ ≤ 2 := sum_geometric_two_le M
    change ∑ n ∈ s, {m : ℕ | x m < y m}.indicator harmW n ≤ _
    linarith

/-- Under standard Lean axioms, $\mathfrak{b}_s(\mathcal{I}_d) = \mathfrak{b}$ for the
asymptotic natural density-zero ideal `Order.Ideal.asymptoticDensityIdeal`. -/
theorem bSubSOne_asymptoticDensityIdeal_eq_boundingNumber :
    bSubSOne Order.Ideal.asymptoticDensityIdeal =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  classical
  let I := Order.Ideal.asymptoticDensityIdeal
  have hIfree : I.IsFree := Order.Ideal.isFree_asymptoticDensityIdeal
  rw [bSubSOne_def, thm_bSubS_eq_vojtasB_ge I I I]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱunb, hℱcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
    let a : (ℕ → ℕ) → ℕ → ℕ := fun f ↦
      Nat.rec 0 fun r prev ↦ max (f r) (2 * prev + 1)
    have ha_succ : ∀ (f : ℕ → ℕ) (r : ℕ), a f (r + 1) = max (f r) (2 * a f r + 1) :=
      fun _ _ ↦ rfl
    have ha_mono : ∀ f : ℕ → ℕ, StrictMono (a f) := fun f ↦
      strictMono_nat_of_lt_succ fun r ↦ by
        rw [ha_succ]
        exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    have hf_le_a : ∀ (f : ℕ → ℕ) (r : ℕ), f r ≤ a f (r + 1) := fun f r ↦ le_max_left _ _
    have h2a_le : ∀ (f : ℕ → ℕ) (r : ℕ), 2 * a f r + 1 ≤ a f (r + 1) :=
      fun f r ↦ le_max_right _ _
    have hex_x : ∀ (f : ℕ → ℕ) (n : ℕ), ∃ r : ℕ, n < a f (r + 1) := fun f n ↦
      ⟨n, lt_of_le_of_lt ((ha_mono f).id_le n) (ha_mono f (Nat.lt_succ_self n))⟩
    let x : (ℕ → ℕ) → ℕ → ℕ := fun f n ↦ Nat.find (hex_x f n)
    have hx_dSet : ∀ f : ℕ → ℕ, x f ∈ dSet I := fun f ↦ by
      rw [mem_dSet_iff]
      intro r
      rw [Order.Ideal.mem_asymptoticDensityIdeal_iff]
      refine ((Set.finite_lt_nat (a f (r + 1))).subset fun n hn ↦ ?_).hasAsymptoticDensity_zero
      simp only [mem_preimage, mem_singleton_iff] at hn
      exact hn ▸ Nat.find_spec (hex_x f n)
    have hx_on_block : ∀ (f : ℕ → ℕ) (r n : ℕ),
        a f r ≤ n → n < a f (r + 1) → x f n = r := fun f r n hlo hhi ↦ by
      have hle : x f n ≤ r := Nat.find_min' (hex_x f n) hhi
      have hge : r ≤ x f n := by
        by_contra! hlt
        have hlt_a : n < a f (x f n + 1) := Nat.find_spec (hex_x f n)
        have hmono : a f (x f n + 1) ≤ a f r := (ha_mono f).monotone hlt
        omega
      omega
    rw [vojtasB_def]
    refine (sInf_le (a := (#(x '' ℱ) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hℱcard))
    refine ⟨x '' ℱ, isVojtasUnbounded_iff.mpr ?_, rfl⟩
    rw [VojtasRel.restrict_dom, VojtasRel.restrict_ran, geIdealRel_dom, geIdealRel_ran,
      univ_inter]
    refine ⟨by rintro _ ⟨f, -, rfl⟩; exact hx_dSet f, fun y hy ↦ ?_⟩
    have hex_hy : ∀ k : ℕ, ∃ K : ℕ, ∀ N ≥ K,
        natInitialDensity {n : ℕ | y n ≤ k} N ≤ (1 / 4 : ℝ) := fun k ↦ by
      have hlim := hasAsymptoticDensity_iff.mp
        (Order.Ideal.mem_asymptoticDensityIdeal_iff.mp (mem_dSet_iff_sublevel.mp hy k))
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨K, hK⟩ := hlim (1 / 4) (by norm_num)
      refine ⟨K, fun N hN ↦ ?_⟩
      have hdist := hK N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg _ N)] at hdist
      exact hdist.le
    choose hy_bound hhy using hex_hy
    obtain ⟨f, hf, hfreq⟩ :=
      Topology.not_isEventuallyBoundedSeq_iff.mp hℱunb fun k ↦ hy_bound (k + 1)
    refine ⟨x f, ⟨f, hf, rfl⟩, ?_⟩
    rw [VojtasRel.restrict_rel, geIdealRel_rel]
    intro hmem
    rw [Order.Ideal.mem_asymptoticDensityIdeal_iff, hasAsymptoticDensity_iff,
      Metric.tendsto_atTop] at hmem
    obtain ⟨K₀, hK₀⟩ := hmem (1 / 4) (by norm_num)
    obtain ⟨k, hkK₀, hk⟩ := Filter.frequently_atTop.mp hfreq K₀
    let N := a f (k + 2)
    have hN_ge_ak1 : a f (k + 1) ≤ N := (ha_mono f).monotone (Nat.le_succ (k + 1))
    have hN_gt_k : k < N :=
      lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans ((ha_mono f).id_le (k + 1)) hN_ge_ak1)
    have hN_ge_K₀ : K₀ ≤ N := le_trans hkK₀ hN_gt_k.le
    have hN_ge_hy : hy_bound (k + 1) ≤ N :=
      le_trans (le_trans hk.le (hf_le_a f k)) hN_ge_ak1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN_gt_k)
    have hdens_x : natInitialDensity {m : ℕ | x f m < y m} N < 1 / 4 := by
      have hdist := hK₀ N hN_ge_K₀
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg _ N)] at hdist
    have hdens_y : natInitialDensity {m : ℕ | y m ≤ k + 1} N ≤ 1 / 4 := hhy (k + 1) N hN_ge_hy
    have hcount_sum : N - a f (k + 1) ≤
        natInitialCount {m : ℕ | y m ≤ k + 1} N + natInitialCount {m : ℕ | x f m < y m} N := by
      rw [natInitialCount_def, natInitialCount_def, ← Finset.sum_add_distrib]
      have hsub : Finset.Ico (a f (k + 1)) N ⊆ Finset.range N := fun m hm ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      have h1 : N - a f (k + 1) = ∑ _m ∈ Finset.Ico (a f (k + 1)) N, (1 : ℕ) := by
        simp [Nat.card_Ico]
      rw [h1]
      refine le_trans (Finset.sum_le_sum fun m hm ↦ ?_)
        (Finset.sum_le_sum_of_subset hsub)
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
      have hxm : x f m = k + 1 := hx_on_block f (k + 1) m hlo hhi
      by_cases hym : y m ≤ k + 1
      · simp [hym]
      · have hxy : x f m < y m := by omega
        simp [hxy]
    have h2a_N : 2 * a f (k + 1) + 1 ≤ N := h2a_le f (k + 1)
    have hcast_sum : ((N : ℝ) - (a f (k + 1) : ℝ)) ≤
        (natInitialCount {m : ℕ | y m ≤ k + 1} N : ℝ) +
          (natInitialCount {m : ℕ | x f m < y m} N : ℝ) := by
      have hnat : (N : ℝ) - (a f (k + 1) : ℝ) = ((N - a f (k + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hN_ge_ak1]
      rw [hnat]
      exact_mod_cast hcount_sum
    have hhalf_lt : (1 / 2 : ℝ) < ((N : ℝ) - (a f (k + 1) : ℝ)) / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hN_pos]
      have : (2 * (a f (k + 1) : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h2a_N
      linarith
    have hle_dens : ((N : ℝ) - (a f (k + 1) : ℝ)) / (N : ℝ) ≤
        natInitialDensity {m : ℕ | y m ≤ k + 1} N +
          natInitialDensity {m : ℕ | x f m < y m} N := by
      rw [natInitialDensity_def, natInitialDensity_def, ← add_div]
      exact div_le_div_of_nonneg_right hcast_sum hN_pos.le
    linarith
  · rw [vojtasB_def]
    refine le_sInf ?_
    rintro _ ⟨B, hB, rfl⟩
    rw [WithTop.coe_le_coe]
    by_contra! hlt
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter] at hB
    have hex_f : ∀ (x : B) (k : ℕ), ∃ N : ℕ, 1 ≤ N ∧
        ∀ n ≥ N, natInitialDensity {m : ℕ | x.1 m ≤ k} n ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      intro x k
      have hlim := hasAsymptoticDensity_iff.mp
        (Order.Ideal.mem_asymptoticDensityIdeal_iff.mp (mem_dSet_iff_sublevel.mp (hB.1 x.2) k))
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
      refine ⟨max N 1, le_max_right _ _, fun n hn ↦ ?_⟩
      have hdist := hN n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg _ n)] at hdist
      exact hdist.le
    choose f hf_pos hf_bound using hex_f
    have hfcard : #(Set.range f) < Cardinal.boundingNumber := Cardinal.mk_range_le.trans_lt hlt
    obtain ⟨h, hh⟩ := Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hfcard)
    let g : ℕ → ℕ := Nat.rec 0 fun k prev ↦ max (prev + 1) (h k)
    have hg_mono : StrictMono g :=
      strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hh_le_g : ∀ k : ℕ, h k ≤ g (k + 1) := fun k ↦ le_max_right _ _
    have hex_y : ∀ n : ℕ, ∃ k : ℕ, n < g (k + 1) := fun n ↦
      ⟨n, lt_of_le_of_lt (hg_mono.id_le n) (hg_mono (Nat.lt_succ_self n))⟩
    let y : ℕ → ℕ := fun n ↦ Nat.find (hex_y n)
    have hy_dSet : y ∈ dSet I := by
      rw [mem_dSet_iff]
      intro k
      rw [Order.Ideal.mem_asymptoticDensityIdeal_iff]
      refine ((Set.finite_lt_nat (g (k + 1))).subset fun n hn ↦ ?_).hasAsymptoticDensity_zero
      simp only [mem_preimage, mem_singleton_iff] at hn
      exact hn ▸ Nat.find_spec (hex_y n)
    obtain ⟨x, hxB, hnot⟩ := hB.2 y hy_dSet
    rw [VojtasRel.restrict_rel, geIdealRel_rel] at hnot
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hh (f ⟨x, hxB⟩) ⟨⟨x, hxB⟩, rfl⟩)
    refine hnot (Order.Ideal.mem_asymptoticDensityIdeal_iff.mpr ?_)
    rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let M : ℕ := max k₀ M₀
    have hM_pow : (1 / 2 : ℝ) ^ (M + 1) < ε / 2 := by
      have hle : (1 / 2 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ M₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact lt_of_le_of_lt hle hM₀
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_const_div_atTop_nhds_zero_nat (g (M + 1) : ℝ)).eventually
        (gt_mem_nhds (half_pos hε)))
    refine ⟨max (g (M + 1)) (max N₁ 1), fun n hn ↦ ?_⟩
    have hn_gM : g (M + 1) ≤ n := le_trans (le_max_left _ _) hn
    have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg _ n)]
    let R := (Finset.Ico M n).filter (fun r ↦ g (r + 1) ≤ n)
    have hpt_range : ∀ m ∈ Finset.range n,
        {m' : ℕ | x m' < y m'}.indicator (1 : ℕ → ℕ) m ≤
          (Set.Iio (g (M + 1))).indicator 1 m +
            ∑ r ∈ R, ({m' : ℕ | x m' ≤ r} : Set ℕ).indicator 1 m := by
      intro m hm_range
      by_cases hxy : x m < y m
      · rw [indicator_of_mem (show m ∈ {m' : ℕ | x m' < y m'} from hxy)]
        by_cases hm_lt : m < g (M + 1)
        · rw [indicator_of_mem (show m ∈ Set.Iio (g (M + 1)) from hm_lt)]
          exact Nat.le_add_right _ _
        · have hm_ge : g (M + 1) ≤ m := Nat.le_of_not_lt hm_lt
          have hym_pos : 0 < y m := by
            by_contra! hy0
            have hy_eq0 : y m = 0 := Nat.eq_zero_of_le_zero hy0
            have hlt_g : m < g (y m + 1) := Nat.find_spec (hex_y m)
            rw [hy_eq0, zero_add] at hlt_g
            have hle_g : g 1 ≤ g (M + 1) := hg_mono.monotone (Nat.succ_le_succ (Nat.zero_le M))
            omega
          let r := y m - 1
          have hr_ge_M : M ≤ r := by
            by_contra! hr_lt
            have hlt_g : m < g (r + 1 + 1) := by
              simpa [r, Nat.sub_add_cancel hym_pos] using Nat.find_spec (hex_y m)
            have hle_g : g (r + 1 + 1) ≤ g (M + 1) :=
              hg_mono.monotone (show r + 1 + 1 ≤ M + 1 by omega)
            omega
          have hgr_le_m : g (r + 1) ≤ m := by
            by_contra! hlt
            exact Nat.find_min (hex_y m) (show r < y m by omega) hlt
          have hm_lt_n : m < n := Finset.mem_range.mp hm_range
          have hgr_le_n : g (r + 1) ≤ n := le_trans hgr_le_m hm_lt_n.le
          have hr_lt_n : r < n := by
            have hr_lt_g : r < g (r + 1) := lt_of_le_of_lt (hg_mono.id_le r)
              (hg_mono (Nat.lt_succ_self r))
            omega
          have hr_mem : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr_ge_M, hr_lt_n⟩,
            hgr_le_n⟩
          have hxm_le : x m ≤ r := by change x m < y m at hxy; omega
          have h1 : 1 ≤ ∑ r' ∈ R, ({m' : ℕ | x m' ≤ r'} : Set ℕ).indicator 1 m := by
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr_mem)
            rw [indicator_of_mem (show m ∈ {m' : ℕ | x m' ≤ r} from hxm_le)]
            rfl
          change (1 : ℕ) ≤ _
          exact le_trans h1 (Nat.le_add_left _ _)
      · rw [indicator_of_notMem (show m ∉ {m' : ℕ | x m' < y m'} from hxy)]
        exact Nat.zero_le _
    have hcount_le : natInitialCount {m : ℕ | x m < y m} n ≤
        g (M + 1) + ∑ r ∈ R, natInitialCount {m : ℕ | x m ≤ r} n := by
      have hsum1 := Finset.sum_le_sum hpt_range
      rw [← natInitialCount_def, Finset.sum_add_distrib, Finset.sum_comm] at hsum1
      have hhead : ∑ m ∈ Finset.range n, (Set.Iio (g (M + 1))).indicator (1 : ℕ → ℕ) m ≤
          g (M + 1) := by
        calc ∑ m ∈ Finset.range n, (Set.Iio (g (M + 1))).indicator (1 : ℕ → ℕ) m
            = ∑ m ∈ Finset.range (g (M + 1)),
                (Set.Iio (g (M + 1))).indicator (1 : ℕ → ℕ) m := by
              have hsplit : Finset.range n = Finset.range (g (M + 1)) ∪ Finset.Ico (g (M + 1)) n :=
                by ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
              have hdisj : Disjoint (Finset.range (g (M + 1))) (Finset.Ico (g (M + 1)) n) :=
                Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
                  have h1 := Finset.mem_range.mp hm₁
                  have h2 := (Finset.mem_Ico.mp hm₂).1
                  omega
              rw [hsplit, Finset.sum_union hdisj]
              have hzero : ∑ m ∈ Finset.Ico (g (M + 1)) n,
                  (Set.Iio (g (M + 1))).indicator (1 : ℕ → ℕ) m = 0 :=
                Finset.sum_eq_zero fun m hm ↦ indicator_of_notMem
                  (fun hlt ↦ not_le_of_gt (show m < g (M + 1) from hlt) (Finset.mem_Ico.mp hm).1)
                  _
              rw [hzero, add_zero]
          _ ≤ ∑ _m ∈ Finset.range (g (M + 1)), (1 : ℕ) :=
              Finset.sum_le_sum fun m hm ↦ by
                rw [indicator_of_mem (show m < g (M + 1) from Finset.mem_range.mp hm)]
                rfl
          _ = g (M + 1) := by simp
      refine hsum1.trans (add_le_add hhead (Finset.sum_le_sum fun r _ ↦ ?_))
      rw [natInitialCount_def]
    have hdens_le : natInitialDensity {m : ℕ | x m < y m} n ≤
        (g (M + 1) : ℝ) / (n : ℝ) + ∑ r ∈ R, natInitialDensity {m : ℕ | x m ≤ r} n := by
      have hcast : (natInitialCount {m : ℕ | x m < y m} n : ℝ) ≤
          (g (M + 1) : ℝ) + ∑ r ∈ R, (natInitialCount {m : ℕ | x m ≤ r} n : ℝ) := by
        exact_mod_cast hcount_le
      calc natInitialDensity {m : ℕ | x m < y m} n
          ≤ ((g (M + 1) : ℝ) + ∑ r ∈ R, (natInitialCount {m : ℕ | x m ≤ r} n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hcast hn_real.le
        _ = (g (M + 1) : ℝ) / (n : ℝ) + ∑ r ∈ R, natInitialDensity {m : ℕ | x m ≤ r} n := by
            simp only [natInitialDensity_def, add_div, Finset.sum_div]
    have htail_le : ∑ r ∈ R, natInitialDensity {m : ℕ | x m ≤ r} n ≤ (1 / 2 : ℝ) ^ (M + 1) := by
      calc ∑ r ∈ R, natInitialDensity {m : ℕ | x m ≤ r} n
          ≤ ∑ r ∈ R, (1 / 2 : ℝ) ^ (r + 2) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_ico := (Finset.mem_filter.mp hr).1
            have hr_ge_M : M ≤ r := (Finset.mem_Ico.mp hr_ico).1
            have hgr_le_n : g (r + 1) ≤ n := (Finset.mem_filter.mp hr).2
            have hr_ge_k₀ : k₀ ≤ r := le_trans (le_max_left _ _) hr_ge_M
            have hf_le_n : f ⟨x, hxB⟩ r ≤ n :=
              le_trans (hk₀ r hr_ge_k₀) (le_trans (hh_le_g r) hgr_le_n)
            exact hf_bound ⟨x, hxB⟩ r n hf_le_n
        _ ≤ ∑ r ∈ Finset.Ico M n, (1 / 2 : ℝ) ^ (r + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = ∑ j ∈ Finset.range (n - M), (1 / 2 : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ j := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show M + j + 2 = (M + 2) + j by omega, pow_add]
        _ = (1 / 2 : ℝ) ^ (M + 2) * ∑ j ∈ Finset.range (n - M), (1 / 2 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) ^ (M + 2) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geometric_two_le (n - M)) (by positivity)
        _ = (1 / 2 : ℝ) ^ (M + 1) := by rw [pow_succ]; ring
    linarith [hN₁ n hn_N₁]

end SummableAndDensityBSubSOne

/-! ### 3. Combinatorial Cardinals of Solecki's Ideal $\mathcal{S}$ -/

section SoleckiIdeal

/-- Under standard Lean axioms, $\mathrm{add}_\omega(\mathcal{S}) = \aleph_1$ for Solecki's
ideal `Order.Ideal.soleckiIdeal`. -/
theorem addOmegaOne_soleckiIdeal_eq_aleph_one :
    addOmegaOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) := by
  classical
  obtain ⟨e⟩ := soleckiOmega_equiv_nat
  let S := Order.Ideal.soleckiIdeal.mapEquiv e
  have hSfree : S.IsFree := Order.Ideal.isFree_soleckiIdeal.mapEquiv e
  refine le_antisymm ?_ ?_
  · obtain ⟨Y, hYcard⟩ := exists_subset_cantor_card_aleph_one
    let 𝒜 : Set (Set Order.Ideal.soleckiOmega) := Order.Ideal.soleckiGenerator '' Y
    rw [addOmegaOne_def, addOmega_def]
    refine (sInf_le (a := (#𝒜 : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hYcard))
    refine ⟨𝒜, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
    · rintro _ ⟨y, -, rfl⟩
      exact Order.Ideal.mem_soleckiIdeal_iff.mpr
        ⟨{y}, fun _ h ↦ mem_iUnion₂.mpr ⟨y, Finset.mem_singleton_self y, h⟩⟩
    · choose F hF using fun n : ℕ ↦ Order.Ideal.mem_soleckiIdeal_iff.mp (hB n)
      let U : Set (ℕ → Bool) := ⋃ n : ℕ, (F n : Set (ℕ → Bool))
      have hU_cnt : U.Countable := Set.countable_iUnion fun n ↦ (F n).countable_toSet
      have hex_y : ∃ y ∈ Y, y ∉ U := by
        by_contra hnone
        push Not at hnone
        have hle : Cardinal.aleph 1 ≤ Cardinal.aleph0 := by
          rw [← hYcard]
          exact (Cardinal.mk_le_mk_of_subset hnone).trans
            (Cardinal.le_aleph0_iff_set_countable.mpr hU_cnt)
        exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
      obtain ⟨y, hyY, hyU⟩ := hex_y
      refine ⟨Order.Ideal.soleckiGenerator y, ⟨y, hyY, rfl⟩, fun n hsub ↦ ?_⟩
      have hy_not_Fn : y ∉ F n := fun hm ↦ hyU (mem_iUnion.mpr ⟨n, hm⟩)
      obtain ⟨A, hyA, hAnot⟩ := exists_soleckiOmega_mem_notMem_finset y (F n) hy_not_Fn
      obtain ⟨u, huF, huA⟩ :=
        mem_iUnion₂.mp (hF n (hsub (Order.Ideal.mem_soleckiGenerator_iff.mpr hyA)))
      exact hAnot u huF (Order.Ideal.mem_soleckiGenerator_iff.mp huA)
  · rw [← addOmegaOne_mapEquiv e Order.Ideal.soleckiIdeal, addOmegaOne_def]
    exact aleph_one_le_addOmega_of_le (le_refl S)

/-- Under standard Lean axioms, $\mathfrak{b}_s(\mathcal{S}) = \aleph_1$ for Solecki's ideal
`Order.Ideal.soleckiIdeal`. -/
theorem bSubSOne_soleckiIdeal_eq_aleph_one :
    bSubSOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) := by
  classical
  obtain ⟨e⟩ := soleckiOmega_equiv_nat
  let S := Order.Ideal.soleckiIdeal.mapEquiv e
  have hSfree : S.IsFree := Order.Ideal.isFree_soleckiIdeal.mapEquiv e
  have hb_eq : bSubSOne Order.Ideal.soleckiIdeal =
      vojtasB ((geIdealRel Order.Ideal.soleckiIdeal).restrict
        (dSet Order.Ideal.soleckiIdeal) (dSet Order.Ideal.soleckiIdeal)) := by
    rw [← bSubSOne_mapEquiv e Order.Ideal.soleckiIdeal, bSubSOne_def,
      thm_bSubS_eq_vojtasB_ge S S S]
    exact vojtasB_geIdealRel_mapEquiv e Order.Ideal.soleckiIdeal Order.Ideal.soleckiIdeal
      Order.Ideal.soleckiIdeal
  refine le_antisymm ?_ ?_
  · rw [hb_eq]
    obtain ⟨w, hw⟩ := exists_surjective_nat (List Bool)
    let d : ℕ → (ℕ → Bool) := fun m ↦ PiNat.prependWord (w m) fun _ ↦ false
    have hd_dense : ∀ A : Order.Ideal.soleckiOmega, ∃ m : ℕ, d m ∈ A.1 := by
      intro A
      have hne : A.1.Nonempty := nonempty_iff_ne_empty.mpr fun hem ↦ by
        have hm := A.2.2
        rw [hem, measure_empty] at hm
        exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hm.symm
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨I, u, hIu, hIsub⟩ := (isOpen_pi_iff.mp A.2.1.isOpen) x₀ hx₀
      let N : ℕ := I.sup id + 1
      let pref : List Bool := List.ofFn (fun i : Fin N ↦ x₀ i.1)
      obtain ⟨m, hm⟩ := hw pref
      refine ⟨m, hIsub fun a haI ↦ ?_⟩
      have ha_lt : a < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) haI)
      have ha_len : a < pref.length := by rw [List.length_ofFn]; exact ha_lt
      have hdm : d m a = x₀ a := by
        dsimp only [d]
        rw [hm, PiNat.prependWord_apply_of_lt ha_len]
        simp only [pref, List.getElem_ofFn]
      simpa [hdm] using (hIu a haI).2
    let c : (ℕ → Bool) → ℕ → (ℕ → Bool) := fun y k ↦
      if k % 2 = 0 then PiNat.flipAt (k / 2) y else d (k / 2)
    have hc_even : ∀ (y : ℕ → Bool) (m : ℕ), c y (2 * m) = PiNat.flipAt m y := by
      intro y m
      simp [c, Nat.mul_mod_right]
    have hc_odd : ∀ (y : ℕ → Bool) (m : ℕ), c y (2 * m + 1) = d m := by
      intro y m
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [c, hdiv]
    have hex_c : ∀ (y : ℕ → Bool) (A : Order.Ideal.soleckiOmega), ∃ k : ℕ, c y k ∈ A.1 := by
      intro y A
      obtain ⟨m, hm⟩ := hd_dense A
      exact ⟨2 * m + 1, (hc_odd y m).symm ▸ hm⟩
    let x : (ℕ → Bool) → Order.Ideal.soleckiOmega → ℕ := fun y A ↦ Nat.find (hex_c y A)
    have hx_dSet : ∀ y : ℕ → Bool, x y ∈ dSet Order.Ideal.soleckiIdeal := fun y ↦ by
      rw [mem_dSet_iff]
      intro k
      refine Order.Ideal.mem_soleckiIdeal_iff.mpr ⟨{c y k}, fun A hA ↦ ?_⟩
      simp only [mem_preimage, mem_singleton_iff] at hA
      have hspec : c y (x y A) ∈ A.1 := Nat.find_spec (hex_c y A)
      exact mem_iUnion₂.mpr ⟨c y k, Finset.mem_singleton_self _, by simpa [hA] using hspec⟩
    obtain ⟨Y, hYcard⟩ := exists_subset_cantor_card_aleph_one
    rw [vojtasB_def]
    refine (sInf_le (a := (#(x '' Y) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hYcard))
    refine ⟨x '' Y, isVojtasUnbounded_iff.mpr ?_, rfl⟩
    rw [VojtasRel.restrict_dom, VojtasRel.restrict_ran, geIdealRel_dom, geIdealRel_ran,
      univ_inter]
    refine ⟨by rintro _ ⟨y, -, rfl⟩; exact hx_dSet y, fun z hz ↦ ?_⟩
    choose F hF using fun r : ℕ ↦
      Order.Ideal.mem_soleckiIdeal_iff.mp (mem_dSet_iff.mp hz r)
    let BadY : Set (ℕ → Bool) :=
      {y : ℕ → Bool | ∃ m : ℕ, PiNat.flipAt m y ∈ ⋃ r : ℕ, (F r : Set (ℕ → Bool))}
    have hBadY_cnt : BadY.Countable := by
      have hsub :
          BadY ⊆ ⋃ m : ℕ, ⋃ r : ℕ, (fun u ↦ PiNat.flipAt m u) '' (F r : Set (ℕ → Bool)) := by
        rintro y ⟨m, hm⟩
        obtain ⟨r, hr⟩ := mem_iUnion.mp hm
        refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨r, PiNat.flipAt m y, hr, ?_⟩⟩
        ext i
        by_cases hi : i = m
        · subst hi; simp [PiNat.flipAt_apply_self]
        · simp [PiNat.flipAt_apply_of_ne hi]
      exact (Set.countable_iUnion fun m ↦ Set.countable_iUnion fun r ↦
        ((F r).finite_toSet.image _).countable).mono hsub
    have hex_y : ∃ y ∈ Y, y ∉ BadY := by
      by_contra hnone
      push Not at hnone
      have hle : Cardinal.aleph 1 ≤ Cardinal.aleph0 := by
        rw [← hYcard]
        exact (Cardinal.mk_le_mk_of_subset hnone).trans
          (Cardinal.le_aleph0_iff_set_countable.mpr hBadY_cnt)
      exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
    obtain ⟨y, hyY, hy_not_BadY⟩ := hex_y
    refine ⟨x y, ⟨y, hyY, rfl⟩, ?_⟩
    rw [VojtasRel.restrict_rel, geIdealRel_rel]
    intro hmem
    obtain ⟨G, hG⟩ := Order.Ideal.mem_soleckiIdeal_iff.mp hmem
    have hflip_inj : Injective (fun m : ℕ ↦ PiNat.flipAt m y) := fun m₁ m₂ heq ↦ by
      by_contra hne
      have h1 : PiNat.flipAt m₁ y m₁ = PiNat.flipAt m₂ y m₁ := congrFun heq m₁
      rw [PiNat.flipAt_apply_self, PiNat.flipAt_apply_of_ne hne] at h1
      cases hy_m : y m₁ <;> simp [hy_m] at h1
    have hGfin : {m : ℕ | PiNat.flipAt m y ∈ G}.Finite :=
      G.finite_toSet.preimage hflip_inj.injOn
    obtain ⟨m, hmG⟩ := (Set.infinite_univ.sdiff hGfin).nonempty
    let v : ℕ → Bool := PiNat.flipAt m y
    let BadF : Finset (ℕ → Bool) := G ∪ (Finset.range (2 * m + 1)).biUnion F
    have hv_not : v ∉ BadF := by
      rw [Finset.mem_union, Finset.mem_biUnion, not_or]
      refine ⟨hmG.2, ?_⟩
      rintro ⟨r, _, hvr⟩
      exact hy_not_BadY ⟨m, mem_iUnion.mpr ⟨r, hvr⟩⟩
    obtain ⟨A, hvA, hAnot⟩ := exists_soleckiOmega_mem_notMem_finset v BadF hv_not
    have hx_le : x y A ≤ 2 * m :=
      Nat.find_min' (hex_c y A) (show c y (2 * m) ∈ A.1 by simpa [hc_even] using hvA)
    have hz_ge : 2 * m + 1 ≤ z A := by
      by_contra! hz_lt
      have hmem_z : A ∈ z ⁻¹' {z A} := rfl
      obtain ⟨u, huF, huA⟩ := mem_iUnion₂.mp (hF (z A) hmem_z)
      exact hAnot u (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨z A, Finset.mem_range.mpr hz_lt, huF⟩))
        (Order.Ideal.mem_soleckiGenerator_iff.mp huA)
    have hxz : x y A < z A := by omega
    obtain ⟨u, huG, huA⟩ := mem_iUnion₂.mp (hG hxz)
    exact hAnot u (Finset.mem_union_left _ huG) (Order.Ideal.mem_soleckiGenerator_iff.mp huA)
  · rw [← bSubSOne_mapEquiv e Order.Ideal.soleckiIdeal]
    exact aleph_one_le_bSubSOne S

/-- Under standard Lean axioms, $\mathfrak{b}_\sigma(\mathcal{S}) = \aleph_1$ for Solecki's
ideal `Order.Ideal.soleckiIdeal`. -/
theorem bSigmaOne_soleckiIdeal_eq_aleph_one :
    bSigmaOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) := by
  obtain ⟨e⟩ := soleckiOmega_equiv_nat
  let S := Order.Ideal.soleckiIdeal.mapEquiv e
  have hSfree : S.IsFree := Order.Ideal.isFree_soleckiIdeal.mapEquiv e
  have hb := (cor_bounds_for_bSigmaOne S).2.1
  rw [bSigmaOne_mapEquiv, bSubSOne_mapEquiv, addOmegaOne_mapEquiv,
    bSubSOne_soleckiIdeal_eq_aleph_one, addOmegaOne_soleckiIdeal_eq_aleph_one, min_self] at hb
  exact hb

end SoleckiIdeal

/-! ### 4. Values for Known Ideals (`thm:value-of-bsigma-bs-add-omega-for-known-ideals`,
`paper.tex:1712-1768`) -/

section Theorem513

/-- Under standard Lean axioms, $\mathfrak{b}_\sigma(\mathrm{Fin}) = \mathfrak{b}_s(\mathrm{Fin}) =
\mathfrak{b} < \infty = \mathrm{add}_\omega(\mathrm{Fin})$. -/
theorem thm_known_ideals_finite :
    bSigmaOne (Order.Ideal.finite ℕ) = (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    bSubSOne (Order.Ideal.finite ℕ) = (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    (Cardinal.boundingNumber : WithTop Cardinal.{0}) < ⊤ ∧
    addOmegaOne (Order.Ideal.finite ℕ) = ⊤ := by
  have hFinFree : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite ℕ
  exact ⟨by simpa [bSigmaOne_def] using bSigma_finite_eq_boundingNumber (Order.Ideal.finite ℕ),
    by simpa [bSubSOne_def] using bSubS_finite_eq_boundingNumber (Order.Ideal.finite ℕ),
    WithTop.coe_lt_top Cardinal.boundingNumber,
    erratum_cor55_finite_addOmegaOne_eq_top⟩

/-- Under standard Lean axioms, $\mathfrak{b}_\sigma(\mathrm{Fin} \otimes \{\emptyset\}) =
\mathfrak{b}_s(\mathrm{Fin} \otimes \{\emptyset\}) = \mathfrak{b} < \infty =
\mathrm{add}_\omega(\mathrm{Fin} \otimes \{\emptyset\})$. -/
theorem thm_known_ideals_finite_fubiniProd_bot :
    bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    (Cardinal.boundingNumber : WithTop Cardinal.{0}) < ⊤ ∧
    addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
      ⊤ := by
  let I := Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))
  let K := I.mapEquiv Nat.pairEquiv
  have hFinFree : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite ℕ
  have hBotProp : (⊥ : Order.Ideal (Set ℕ)).IsProper := by
    rw [← Order.Ideal.principal_bot, Order.Ideal.isProper_principal_iff]
    exact bot_ne_top
  have hIfree : I.IsFree := isFree_fubiniProd_of_isFree_of_isProper hFinFree hBotProp
  have hKfree : K.IsFree := hIfree.mapEquiv Nat.pairEquiv
  have hbs : bSubSOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
    rw [thm_bSubSOne_fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))]
    exact thm_known_ideals_finite.2.1
  have hadd : addOmegaOne I = ⊤ := by
    rw [← addOmegaOne_mapEquiv Nat.pairEquiv I, addOmegaOne_eq_top_iff_isCountablyGenerated,
      Order.Ideal.isCountablyGenerated_mapEquiv_iff]
    exact Order.Ideal.isCountablyGenerated_fubiniProd_bot_finite ℕ ℕ
  have hsig : bSigmaOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
    rw [← bSigmaOne_mapEquiv Nat.pairEquiv I, (cor_bounds_for_bSigmaOne K).2.1,
      bSubSOne_mapEquiv, addOmegaOne_mapEquiv, hbs, hadd, min_top_right]
  exact ⟨hsig, hbs, WithTop.coe_lt_top Cardinal.boundingNumber, hadd⟩

/-- Using the Bartoszyński--Hrušák pillars for $\mathcal{I}_d$ and $\mathcal{I}_{1/n}$,
$\mathfrak{b}_\sigma(\mathcal{I}_d) = \mathrm{add}_\omega(\mathcal{I}_d) = \mathrm{add}(\mathcal{N})
\le \mathfrak{b} = \mathfrak{b}_s(\mathcal{I}_d)$. -/
theorem thm_known_ideals_density :
    bSigmaOne Order.Ideal.asymptoticDensityIdeal =
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
    addOmegaOne Order.Ideal.asymptoticDensityIdeal =
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
    Cardinal.addLebesgueNull ≤ Cardinal.boundingNumber ∧
    bSubSOne Order.Ideal.asymptoticDensityIdeal =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  let I := Order.Ideal.asymptoticDensityIdeal
  have hIfree : I.IsFree := Order.Ideal.isFree_asymptoticDensityIdeal
  have hIP : I.IsPIdeal := Order.Ideal.isPIdeal_asymptoticDensityIdeal
  have hadd : addOmegaOne I = (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) :=
    (prop_addOmegaOne_eq_addStar_of_isPIdeal hIP).trans
      Order.Ideal.hrusak_addStar_asymptoticDensityIdeal_eq_addLebesgueNull
  have hbs : bSubSOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
    bSubSOne_asymptoticDensityIdeal_eq_boundingNumber
  have hsig : bSigmaOne I = (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
    rw [(cor_bounds_for_bSigmaOne I).2.1, hbs, hadd]
    exact min_eq_right (WithTop.coe_le_coe.mpr Cardinal.addLebesgueNull_le_boundingNumber)
  exact ⟨hsig, hadd, Cardinal.addLebesgueNull_le_boundingNumber, hbs⟩

/-- Using the Bartoszyński--Hrušák pillar for $\mathcal{I}_{1/n}$,
$\mathfrak{b}_\sigma(\mathcal{I}_{1/n}) = \mathrm{add}_\omega(\mathcal{I}_{1/n}) =
\mathrm{add}(\mathcal{N}) \le \mathfrak{b} = \mathfrak{b}_s(\mathcal{I}_{1/n})$. -/
theorem thm_known_ideals_summable :
    bSigmaOne Order.Ideal.harmonicSummableIdeal =
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
    addOmegaOne Order.Ideal.harmonicSummableIdeal =
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
    Cardinal.addLebesgueNull ≤ Cardinal.boundingNumber ∧
    bSubSOne Order.Ideal.harmonicSummableIdeal =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  let I := Order.Ideal.harmonicSummableIdeal
  have hIfree : I.IsFree := Order.Ideal.isFree_harmonicSummableIdeal
  have hIP : I.IsPIdeal := Order.Ideal.isPIdeal_harmonicSummableIdeal
  have hadd : addOmegaOne I = (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) :=
    (prop_addOmegaOne_eq_addStar_of_isPIdeal hIP).trans
      Order.Ideal.bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull
  have hbs : bSubSOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
    bSubSOne_summableIdeal_eq_boundingNumber
  have hsig : bSigmaOne I = (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
    rw [(cor_bounds_for_bSigmaOne I).2.1, hbs, hadd]
    exact min_eq_right (WithTop.coe_le_coe.mpr Cardinal.addLebesgueNull_le_boundingNumber)
  exact ⟨hsig, hadd, Cardinal.addLebesgueNull_le_boundingNumber, hbs⟩

/-- Under standard Lean axioms, $\mathfrak{b}_\sigma(\mathrm{Fin} \otimes \mathrm{Fin}) =
\mathfrak{b}_s(\mathrm{Fin} \otimes \mathrm{Fin}) = \mathrm{add}_\omega(\mathrm{Fin} \otimes
\mathrm{Fin}) = \mathfrak{b}$. -/
theorem thm_known_ideals_finite_fubiniProd_finite :
    bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  have hFinFree : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite ℕ
  have hprod := thm_bnumbers_fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)
  have hbs : bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
    hprod.1.trans thm_known_ideals_finite.2.1
  have hsig : bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
    rw [hprod.2.1, thm_known_ideals_finite.1, min_self]
  exact ⟨hsig, hbs, exm_addOmegaOne_finite_fubiniProd_finite.1⟩

/-- Under standard Lean axioms, $\mathfrak{b}_\sigma(\{\emptyset\} \otimes \mathrm{Fin}) =
\mathfrak{b}_s(\{\emptyset\} \otimes \mathrm{Fin}) = \mathrm{add}_\omega(\{\emptyset\} \otimes
\mathrm{Fin}) = \mathfrak{b}$. -/
theorem thm_known_ideals_bot_fubiniProd_finite :
    bSigmaOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    bSubSOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    addOmegaOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  let I := Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)
  let K := I.mapEquiv Nat.pairEquiv
  have hIfree : I.IsFree := Order.Ideal.isFree_bot_fubiniProd (Order.Ideal.isFree_finite ℕ)
  have hIP : I.IsPIdeal := Order.Ideal.isPIdeal_bot_fubiniProd Order.Ideal.isPIdeal_finite_nat
  have hKfree : K.IsFree := hIfree.mapEquiv Nat.pairEquiv
  have hKP : K.IsPIdeal := hIP.mapEquiv Nat.pairEquiv
  have hadd : addOmegaOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
    rw [← addOmegaOne_mapEquiv Nat.pairEquiv I, prop_addOmegaOne_eq_addStar_of_isPIdeal hKP,
      Order.Ideal.addStar_congr_equiv Nat.pairEquiv fun _ ↦ Order.Ideal.mem_mapEquiv_iff]
    exact addStar_bot_fubiniProd_finite_eq_boundingNumber
  have hbs : bSubSOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
    bSubSOne_bot_fubiniProd_finite_eq_boundingNumber
  have hsig : bSigmaOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
    rw [← bSigmaOne_mapEquiv Nat.pairEquiv I, (cor_bounds_for_bSigmaOne K).2.1,
      bSubSOne_mapEquiv, addOmegaOne_mapEquiv, hbs, hadd, min_self]
  exact ⟨hsig, hbs, hadd⟩

/-- Under standard Lean axioms, $\mathfrak{b}_\sigma(\mathcal{S}) = \mathfrak{b}_s(\mathcal{S}) =
\mathrm{add}_\omega(\mathcal{S}) = \aleph_1$ for Solecki's ideal `Order.Ideal.soleckiIdeal`. -/
theorem thm_known_ideals_soleckiIdeal :
    bSigmaOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
    bSubSOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
    addOmegaOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) :=
  ⟨bSigmaOne_soleckiIdeal_eq_aleph_one, bSubSOne_soleckiIdeal_eq_aleph_one,
    addOmegaOne_soleckiIdeal_eq_aleph_one⟩

/-- Bundled evaluations of $\mathfrak{b}_\sigma$, $\mathfrak{b}_s$, and $\mathrm{add}_\omega$ for
$\mathrm{Fin}$, $\mathrm{Fin} \otimes \{\emptyset\}$, $\mathcal{I}_d$, $\mathcal{I}_{1/n}$,
$\mathrm{Fin} \otimes \mathrm{Fin}$, $\{\emptyset\} \otimes \mathrm{Fin}$, and $\mathcal{S}$. -/
theorem thm_value_of_bsigma_bs_add_omega_for_known_ideals :
    (bSigmaOne (Order.Ideal.finite ℕ) = (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      bSubSOne (Order.Ideal.finite ℕ) = (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) < ⊤ ∧
      addOmegaOne (Order.Ideal.finite ℕ) = ⊤) ∧
    (bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) < ⊤ ∧
      addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
        ⊤) ∧
    (bSigmaOne Order.Ideal.asymptoticDensityIdeal =
        (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
      addOmegaOne Order.Ideal.asymptoticDensityIdeal =
        (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
      Cardinal.addLebesgueNull ≤ Cardinal.boundingNumber ∧
      bSubSOne Order.Ideal.asymptoticDensityIdeal =
        (Cardinal.boundingNumber : WithTop Cardinal.{0})) ∧
    (bSigmaOne Order.Ideal.harmonicSummableIdeal =
        (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
      addOmegaOne Order.Ideal.harmonicSummableIdeal =
        (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) ∧
      Cardinal.addLebesgueNull ≤ Cardinal.boundingNumber ∧
      bSubSOne Order.Ideal.harmonicSummableIdeal =
        (Cardinal.boundingNumber : WithTop Cardinal.{0})) ∧
    (bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (Order.Ideal.finite ℕ)) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0})) ∧
    (bSigmaOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      bSubSOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
      addOmegaOne (Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)) =
        (Cardinal.boundingNumber : WithTop Cardinal.{0})) ∧
    (bSigmaOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
      bSubSOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
      addOmegaOne Order.Ideal.soleckiIdeal = (Cardinal.aleph 1 : WithTop Cardinal.{0})) :=
  ⟨thm_known_ideals_finite, thm_known_ideals_finite_fubiniProd_bot, thm_known_ideals_density,
    thm_known_ideals_summable, thm_known_ideals_finite_fubiniProd_finite,
    thm_known_ideals_bot_fubiniProd_finite, thm_known_ideals_soleckiIdeal⟩

end Theorem513

/-! ### 5. Separation Remarks and $\mathrm{Fin} \otimes \mathcal{S}$ (`paper.tex:1770-1778`) -/

section SeparationRemarksAndExample514

/-- Under standard Lean axioms, $\mathrm{Fin} \otimes \{\emptyset\}$ is not a $P$-ideal. -/
theorem not_isPIdeal_finite_fubiniProd_bot :
    ¬ (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))).IsPIdeal :=
  Order.Ideal.not_isPIdeal_fubiniProd_bot (Order.Ideal.isFree_finite ℕ)

/-- Under standard Lean axioms, the separation $\mathfrak{b}_\sigma(\mathcal{I}) =
\mathfrak{b}_s(\mathcal{I}) < \mathrm{add}_\omega(\mathcal{I})$ holds for both the $P$-ideal
$\mathrm{Fin}$ and the non-$P$-ideal $\mathrm{Fin} \otimes \{\emptyset\}$. -/
theorem remark_zfc_bSigmaOne_eq_bSubSOne_lt_addOmegaOne :
    ((Order.Ideal.finite ℕ).IsPIdeal ∧
      bSigmaOne (Order.Ideal.finite ℕ) = bSubSOne (Order.Ideal.finite ℕ) ∧
      bSubSOne (Order.Ideal.finite ℕ) < addOmegaOne (Order.Ideal.finite ℕ)) ∧
    (¬ (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))).IsPIdeal ∧
      bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) =
        bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) ∧
      bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ))) <
        addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) (⊥ : Order.Ideal (Set ℕ)))) := by
  obtain ⟨h1s, h1b, h1lt, h1a⟩ := thm_known_ideals_finite
  obtain ⟨h2s, h2b, h2lt, h2a⟩ := thm_known_ideals_finite_fubiniProd_bot
  exact ⟨⟨Order.Ideal.isPIdeal_finite_nat, h1s.trans h1b.symm, by rw [h1b, h1a]; exact h1lt⟩,
    ⟨not_isPIdeal_finite_fubiniProd_bot, h2s.trans h2b.symm, by rw [h2b, h2a]; exact h2lt⟩⟩

/-- Under `Cardinal.addLebesgueNull < Cardinal.boundingNumber` ($\mathrm{add}(\mathcal{N}) <
\mathfrak{b}$) and the Bartoszyński--Hrušák pillars, the separation
$\mathfrak{b}_\sigma(\mathcal{I}) = \mathrm{add}_\omega(\mathcal{I}) <
\mathfrak{b}_s(\mathcal{I})$ holds for the $P$-ideals $\mathcal{I}_d$ and $\mathcal{I}_{1/n}$. -/
theorem remark_addNullLtBounding_bSigmaOne_eq_addOmegaOne_lt_bSubSOne
    (h : Cardinal.addLebesgueNull < Cardinal.boundingNumber) :
    (Order.Ideal.asymptoticDensityIdeal.IsPIdeal ∧
      bSigmaOne Order.Ideal.asymptoticDensityIdeal =
        addOmegaOne Order.Ideal.asymptoticDensityIdeal ∧
      addOmegaOne Order.Ideal.asymptoticDensityIdeal <
        bSubSOne Order.Ideal.asymptoticDensityIdeal) ∧
    (Order.Ideal.harmonicSummableIdeal.IsPIdeal ∧
      bSigmaOne Order.Ideal.harmonicSummableIdeal =
        addOmegaOne Order.Ideal.harmonicSummableIdeal ∧
      addOmegaOne Order.Ideal.harmonicSummableIdeal <
        bSubSOne Order.Ideal.harmonicSummableIdeal) := by
  obtain ⟨hds, hda, _, hdb⟩ := thm_known_ideals_density
  obtain ⟨hss, hsa, _, hsb⟩ := thm_known_ideals_summable
  have hlt : (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) <
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
    WithTop.coe_lt_coe.mpr h
  refine ⟨⟨Order.Ideal.isPIdeal_asymptoticDensityIdeal, hds.trans hda.symm, ?_⟩,
    ⟨Order.Ideal.isPIdeal_harmonicSummableIdeal, hss.trans hsa.symm, ?_⟩⟩
  · rw [hda, hdb]; exact hlt
  · rw [hsa, hsb]; exact hlt

/-- Under standard Lean axioms, $\mathrm{Fin} \otimes \mathcal{S}$ is a non-$P$-ideal satisfying
$\mathfrak{b}_\sigma(\mathrm{Fin} \otimes \mathcal{S}) = \mathrm{add}_\omega(\mathrm{Fin} \otimes
\mathcal{S}) = \aleph_1$ and $\mathfrak{b}_s(\mathrm{Fin} \otimes \mathcal{S}) = \mathfrak{b}$;
in particular, when `Cardinal.aleph 1 < Cardinal.boundingNumber` ($\aleph_1 < \mathfrak{b}$),
$\mathfrak{b}_\sigma(\mathrm{Fin} \otimes \mathcal{S}) = \mathrm{add}_\omega(\mathrm{Fin} \otimes
\mathcal{S}) < \mathfrak{b}_s(\mathrm{Fin} \otimes \mathcal{S})$. -/
theorem exm_finite_fubiniProd_soleckiIdeal :
    ¬ (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal).IsPIdeal ∧
    bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal) =
      (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
    addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal) =
      (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
    bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    (Cardinal.aleph 1 < Cardinal.boundingNumber →
      bSigmaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal) =
        addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal) ∧
      addOmegaOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal) <
        bSubSOne (Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal)) := by
  let I := Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal
  have hnP : ¬ I.IsPIdeal :=
    Order.Ideal.not_isPIdeal_fubiniProd (Order.Ideal.isFree_finite ℕ)
      Order.Ideal.isFree_soleckiIdeal
  obtain ⟨e⟩ := soleckiOmega_equiv_nat
  let S := Order.Ideal.soleckiIdeal.mapEquiv e
  have hFinFree : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite ℕ
  have hSfree : S.IsFree := Order.Ideal.isFree_soleckiIdeal.mapEquiv e
  let eProd : ℕ × Order.Ideal.soleckiOmega ≃ ℕ × ℕ := Equiv.prodCongr (Equiv.refl ℕ) e
  have hProd_eq : Order.Ideal.fubiniProd (Order.Ideal.finite ℕ) S = I.mapEquiv eProd := by
    simpa [eProd, Order.Ideal.mapEquiv_refl] using
      fubiniProd_mapEquiv (Equiv.refl ℕ) e (Order.Ideal.finite ℕ) Order.Ideal.soleckiIdeal
  have hFub := thm_bnumbers_fubiniProd (Order.Ideal.finite ℕ) S
  have hbs : bSubSOne I = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
    rw [← bSubSOne_mapEquiv eProd I, ← hProd_eq, hFub.1]
    exact thm_known_ideals_finite.2.1
  have hsig : bSigmaOne I = (Cardinal.aleph 1 : WithTop Cardinal.{0}) := by
    rw [← bSigmaOne_mapEquiv eProd I, ← hProd_eq, hFub.2.1, thm_known_ideals_finite.1,
      bSigmaOne_mapEquiv, bSigmaOne_soleckiIdeal_eq_aleph_one]
    exact min_eq_right (WithTop.coe_le_coe.mpr Cardinal.aleph_one_le_boundingNumber)
  have hadd_le : addOmegaOne I ≤ (Cardinal.aleph 1 : WithTop Cardinal.{0}) := by
    rw [← addOmegaOne_mapEquiv eProd I, ← hProd_eq]
    refine hFub.2.2.trans ?_
    rw [thm_known_ideals_finite.2.2.2, addOmegaOne_mapEquiv, addOmegaOne_soleckiIdeal_eq_aleph_one,
      min_top_left]
  have hadd_ge : (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ addOmegaOne I := by
    let K := (I.mapEquiv eProd).mapEquiv Nat.pairEquiv
    rw [← addOmegaOne_mapEquiv eProd I, ← addOmegaOne_mapEquiv Nat.pairEquiv (I.mapEquiv eProd),
      addOmegaOne_def]
    exact aleph_one_le_addOmega_of_le (le_refl K)
  have hadd : addOmegaOne I = (Cardinal.aleph 1 : WithTop Cardinal.{0}) :=
    le_antisymm hadd_le hadd_ge
  refine ⟨hnP, hsig, hadd, hbs, fun hlt ↦ ⟨hsig.trans hadd.symm, ?_⟩⟩
  rw [hadd, hbs, WithTop.coe_lt_coe]
  exact hlt

end SeparationRemarksAndExample514

end Papers.arxiv_2308_09557
