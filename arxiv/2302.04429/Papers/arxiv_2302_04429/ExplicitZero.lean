module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.IntegralReduction
public import Papers.arxiv_2302_04429.ExplicitFormulas
import PaperLib.NumberTheory.LocalField.WeilConstant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-!
# Sharp Integrability and Partition Bijection for the Ramified Siegel Series

This module establishes the corrected domain of absolute integrability for the ramified Siegel
series (Remark 2.1, Formalization Note #1) together with the partition-bijection infrastructure
reindexing the $t = 0$ contributing orbit sum over $(\sigma, h, \varepsilon)$ into ordered
$\sigma$-stable partitions $(L, \nu)$ for Masahiro Watanabe, *On the calculation of the ramified
Siegel series* (`arXiv:2302.04429v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.integrable_siegelIntegrand_of_re_gt`,
  `Papers.arxiv_2302_04429.siegelSeriesIntegral_eq_bochner_of_re_gt`,
  `Papers.arxiv_2302_04429.siegelSeries_eq_bochner_of_re_gt`: absolute integrability and
  agreement of the truncated limit with the full Bochner integral over $\mathrm{Sym}_n(F)$
  whenever $\mathrm{Re}(s) > n$.
- `Papers.arxiv_2302_04429.integrable_siegelIntegrand_last`,
  `Papers.arxiv_2302_04429.siegelSeries_last_eq_bochner`: unconditional integrability for
  $\varphi = f_n$ across all $s \in \mathbb{C}$ and $B \in \mathrm{Sym}_n(F)$.
- `Papers.arxiv_2302_04429.not_integrable_siegelIntegrand_padicThree`: $\mathbb{Q}_3$ witness
  at $n = 1$, $t = 0$, $s = 1/2$ showing `siegelIntegrand` fails to be integrable for $0 <
  \mathrm{Re}(s) \le n$ (Remark 2.1, Formalization Note #1).
- `Papers.arxiv_2302_04429.HSet`, `Papers.arxiv_2302_04429.EpsSet`,
  `Papers.arxiv_2302_04429.lnToH`, `Papers.arxiv_2302_04429.hToLN`,
  `Papers.arxiv_2302_04429.hToLN_mem`, `Papers.arxiv_2302_04429.lnToH_mem`,
  `Papers.arxiv_2302_04429.lnToH_hToLN`, `Papers.arxiv_2302_04429.hToLN_props`,
  `Papers.arxiv_2302_04429.sum_contribZeroFinset_eq`: bijection between $t = 0$ exponent
  tuples $h$ and pairs $(L, \nu)$ of ordered $\sigma$-stable partitions and step vectors, plus
  splitting of the $t = 0$ contributing orbit sum.

## Source correspondence

- `main.tex` lines 323–326 (Remark 2.1) and lines 846–955
  (partition reindexing for the $t = 0$ orbit sum).

## Formalization notes

- **Remark 2.1 (`main.tex:323-326`)**: The claim that the Siegel series integral is absolutely
  integrable for $\mathrm{Re}(s) > 0$ fails in general on $0 < \mathrm{Re}(s) \le n$; absolute
  integrability holds for all $\varphi \in I_n(\omega, s - (n+1)/2)^{\Gamma,\omega}$ and all
  $B \in \mathrm{Sym}_n(F)$ when $\mathrm{Re}(s) > n$ (`integrable_siegelIntegrand_of_re_gt`),
  and fails at $n = 1$, $t = 0$, $s = 1/2$ over $\mathbb{Q}_3$
  (`not_integrable_siegelIntegrand_padicThree`).
-/

public section

namespace Papers.arxiv_2302_04429

open Filter IsLocalRing IsNonarchimedeanLocalField Matrix MeasureTheory TauCeti
open scoped ENNReal Topology ValuativeRel

/-! ### Section 1: Sharp Integrability, Bochner Agreement, and $\mathbb{Q}_3$ Witness -/

section IntegrabilityAndBochner

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma siegelUnipUpper_iwahoriRepSym {ϖ : Fˣ} {n : ℕ} {δ : 𝒪[F]ˣ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    siegelUnipUpper (iwahoriRepSym ϖ h_idx : Matrix (Fin n) (Fin n) F) (isSymm_coe _) =
      siegelUnipUpper (iwahoriRepMat ϖ σ h ε) (isSymm_iwahoriRepMat ϖ h_idx) := by
  ext x y; simp [coe_siegelUnipUpper, coe_iwahoriRepSym]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma norm_quadChar_eq_one {ω : Fˣ →* ℂˣ} (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (x : Fˣ) :
    ‖(ω x : ℂ)‖ = 1 := by
  have hsq : ‖(ω x : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hω x, Units.val_one, norm_one]
  nlinarith [norm_nonneg (ω x : ℂ)]

private lemma coe_unit_mul_zpow_mem_valuationBall_iff_local {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (k m : ℤ) :
    ((u : 𝒪[F]) : F) * (ϖ : F) ^ k ∈ valuationBall F m ↔ m ≤ k := by
  have hu : ((u : 𝒪[F]) : F) * (ϖ : F) ^ k ≠ 0 :=
    mul_ne_zero (fun h ↦ u.ne_zero (Subtype.ext h)) (zpow_ne_zero k ϖ.ne_zero)
  have hval : normalizedValuationWithZero F (((u : 𝒪[F]) : F) * (ϖ : F) ^ k) =
      WithZero.exp k := by
    change normalizedValuationWithZero F ((Units.mk0 _ hu : Fˣ) : F) = _
    rw [TauCeti.normalizedValuationWithZero_coe,
      show Units.mk0 (((u : 𝒪[F]) : F) * (ϖ : F) ^ k) hu =
        Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u * ϖ ^ k by ext; simp,
      map_mul, (TauCeti.normalizedValuation_eq_one_iff _).mpr
        ((TauCeti.normalizedAbsoluteValue_eq_one_iff _).mp (normalizedAbsoluteValue_coe_unit u)),
      one_mul, map_zpow, hϖ, ← ofAdd_zsmul, zsmul_one]; rfl
  rw [TauCeti.mem_valuationBall_iff, hval, WithZero.exp_le_exp]; exact or_iff_right hu

private lemma symCongr_mem_symLattice_iff_local {n : ℕ} (γ : GL (Fin n) 𝒪[F]) (k : ℤ)
    (X : symSubmodule F n) (hX : X ∈ symLattice F n k) :
    symCongr (γ.val.map (algebraMap 𝒪[F] F)) X ∈ symLattice F n k := by
  rw [mem_symLattice_iff, mem_matrixLattice_iff] at hX ⊢
  intro i j
  rw [coe_symCongr, Matrix.mul_apply]
  refine (valuationBallAddSubgroup F k).sum_mem fun c _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (valuationBallAddSubgroup F k).sum_mem fun d _ ↦ ?_
  have hV (a b : Fin n) : (γ.val.map (algebraMap 𝒪[F] F)) a b ∈ valuationBall F 0 :=
    valuationBall_zero (K := F) ▸ SetLike.mem_coe.mpr (γ.val a b).2
  simpa [mem_valuationBallAddSubgroup_iff] using
    mul_mem_valuationBall (mul_mem_valuationBall (hV i d) (hX d c)) (hV j c)

private lemma symLattice_monotone {n : ℕ} :
    Monotone (fun N : ℕ ↦ symLattice F n (-(N : ℤ))) := by
  intro a b hab X hX
  rw [mem_symLattice_iff, mem_matrixLattice_iff] at hX ⊢
  intro i j
  exact (mem_valuationBall_iff.mp (hX i j)).imp id fun h1 ↦
    (WithZero.exp_le_exp.mpr (by omega)).trans h1

private lemma symLattice_iUnion_univ (n : ℕ) :
    (⋃ N : ℕ, symLattice F n (-(N : ℤ))) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun X ↦ Set.mem_iUnion.mpr ?_
  let e := Fintype.equivFin (Fin n × Fin n)
  obtain ⟨m, hm⟩ := exists_mem_localLatticeBox (F := F)
    (fun k ↦ (X : Matrix (Fin n) (Fin n) F) (e.symm k).1 (e.symm k).2)
  refine ⟨(-m).toNat, ?_⟩
  rw [mem_symLattice_iff, mem_matrixLattice_iff]
  intro i j
  have hmem := mem_localLatticeBox_iff.mp hm (e (i, j))
  simp only [Equiv.symm_apply_apply] at hmem
  exact (mem_valuationBall_iff.mp hmem).imp id fun h1 ↦
    (WithZero.exp_le_exp.mpr (by omega)).trans h1

private lemma symAddHaar_compl_nondegSymSet_ae [MeasurableSpace F] [BorelSpace F] (n : ℕ) :
    ∀ᵐ X ∂(symAddHaar F n), X ∈ nondegSymSet F n := by
  rw [ae_iff]
  exact symAddHaar_compl_nondegSymSet F n

private lemma set_univ_ae_nondegSymSet [MeasurableSpace F] [BorelSpace F] (n : ℕ) :
    (nondegSymSet F n) =ᵐ[symAddHaar F n] Set.univ := by
  rw [ae_eq_set]
  exact ⟨by rw [Set.sdiff_univ, measure_empty],
    by rw [← Set.compl_eq_univ_sdiff]; exact symAddHaar_compl_nondegSymSet F n⟩

private lemma siegelSeriesIntegral_eq_bochner_of_integrable [MeasurableSpace F] [BorelSpace F]
    {n : ℕ} {ψ : AddChar F ℂ} {φ : GLSymplectic (Fin n) F → ℂ} {B : symSubmodule F n}
    (hint : Integrable (siegelIntegrand ψ φ B) (symAddHaar F n)) :
    siegelSeriesIntegral ψ φ B = siegelBochnerIntegral ψ φ B := by
  have htend := MeasureTheory.tendsto_setIntegral_of_monotone
    (μ := symAddHaar F n) (f := siegelIntegrand ψ φ B)
    (fun N : ℕ ↦ (isOpen_symLattice F n (-(N : ℤ))).measurableSet)
    symLattice_monotone
    (by rw [symLattice_iUnion_univ]; exact hint.integrableOn)
  rw [symLattice_iUnion_univ, setIntegral_univ] at htend
  have htr : (fun i : ℕ ↦ ∫ X in symLattice F n (-(i : ℤ)), siegelIntegrand ψ φ B X
      ∂(symAddHaar F n)) = siegelTruncatedIntegral ψ φ B := by
    ext i; exact (siegelTruncatedIntegral_def ψ φ B i).symm
  rw [htr, ← siegelBochnerIntegral_def] at htend
  rw [siegelSeriesIntegral_def]
  exact htend.limUnder_eq

private lemma neg_sum_min_upperIdx_le (n : ℕ) (h : Fin n → ℤ) :
    -(∑ p : UpperIdx n, min (h p.1.1) (h p.1.2)) ≤
      ∑ i : Fin n, ((n : ℤ) * ((-h i).toNat : ℤ) - ((h i).toNat : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (UpperIdx 0) := Fintype.card_eq_zero_iff.mp (card_upperIdx 0)
    simp
  · let p : Fin n → ℤ := fun i ↦ ((h i).toNat : ℤ)
    let m : Fin n → ℤ := fun i ↦ ((-h i).toNat : ℤ)
    have hpm (i : Fin n) : h i = p i - m i := by dsimp [p, m]; omega
    have hmin (i j : Fin n) : -min (h i) (h j) ≤ m i + m j := by
      dsimp [m]; omega
    let D : Finset (UpperIdx n) := Finset.univ.filter fun q : UpperIdx n ↦ q.1.1 = q.1.2
    let S : Finset (UpperIdx n) := Finset.univ.filter fun q : UpperIdx n ↦ q.1.1 < q.1.2
    have hdisj : Disjoint D S := Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ h1.not_lt h2
    have hunion : D ∪ S = Finset.univ := by
      ext q
      simp only [D, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (lt_or_eq_of_le q.2).symm
    rw [← hunion, Finset.sum_union hdisj, neg_add]
    have hD : -(∑ q ∈ D, min (h q.1.1) (h q.1.2)) = ∑ i : Fin n, (m i - p i) := by
      have hbij : (∑ q ∈ D, min (h q.1.1) (h q.1.2)) = ∑ i : Fin n, h i := by
        refine Finset.sum_bij (fun q _ ↦ q.1.1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ Subtype.ext (Prod.ext hab <|
            (Finset.mem_filter.mp ha).2.symm.trans (hab ▸ (Finset.mem_filter.mp hb).2)))
          (fun i _ ↦ ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, min_self])
      rw [hbij, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpm i]; ring
    have hS_le : -(∑ q ∈ S, min (h q.1.1) (h q.1.2)) ≤ ∑ q ∈ S, (m q.1.1 + m q.1.2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun q _ ↦ hmin q.1.1 q.1.2
    let S' : Finset (Fin n × Fin n) := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2
    have hS_bij : (∑ q ∈ S, (m q.1.1 + m q.1.2)) = ∑ q ∈ S', (m q.1 + m q.2) :=
      Finset.sum_bij (fun q _ ↦ q.1)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ _ _ hab ↦ Subtype.ext hab)
        (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2.le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hS'_eq : (∑ q ∈ S', (m q.1 + m q.2)) = ∑ i : Fin n, ((n - 1 : ℕ) : ℤ) * m i := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ q ∈ S', m q.1) =
          ∑ i : Fin n, ((Finset.univ.filter (i < ·)).card : ℤ) * m i := by
        simp only [S', Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finset.sum_ite]
      have h2 : (∑ q ∈ S', m q.2) =
          ∑ j : Fin n, ((Finset.univ.filter (· < j)).card : ℤ) * m j := by
        simp only [S', Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Finset.sum_ite]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdisj_i : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
        Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ lt_asymm hk1 hk2
      have hunion_i : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) =
          Finset.univ.erase i := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        rw [ne_comm, ne_iff_lt_or_gt, or_comm]
      have hcard_i : (Finset.univ.filter (i < ·)).card + (Finset.univ.filter (· < i)).card =
          n - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj_i, hunion_i, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_fin]
      have hcard_z : ((Finset.univ.filter (i < ·)).card : ℤ) +
          ((Finset.univ.filter (· < i)).card : ℤ) = ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hcard_i
      rw [← add_mul, hcard_z]
    calc -(∑ q ∈ D, min (h q.1.1) (h q.1.2)) + -(∑ q ∈ S, min (h q.1.1) (h q.1.2))
        = ∑ i : Fin n, (m i - p i) + -(∑ q ∈ S, min (h q.1.1) (h q.1.2)) := by rw [hD]
      _ ≤ ∑ i : Fin n, (m i - p i) + ∑ i : Fin n, ((n - 1 : ℕ) : ℤ) * m i := by
          gcongr
          exact hS_le.trans_eq (hS_bij.trans hS'_eq)
      _ = ∑ i : Fin n, ((n : ℤ) * m i - p i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [hn1]; ring

private def intSumEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | .inl k => (k : ℤ)
    | .inr k => -(k + 1 : ℤ)
  invFun z := if 0 ≤ z then .inl z.toNat else .inr ((-z).toNat - 1)
  left_inv x := by
    rcases x with k | k
    · simp
    · simp only [show ¬(0 : ℤ) ≤ -(k + 1 : ℤ) by omega, ↓reduceIte]
      rw [show (- -(k + 1 : ℤ)).toNat - 1 = k by omega]
  right_inv z := by
    by_cases hz : 0 ≤ z
    · simp [hz]
    · simp [hz]; omega

private lemma summable_geom_int {q : ℝ} (hq : 1 < q) {α : ℝ} (hα : 0 < α) :
    Summable (fun z : ℤ ↦ q ^ (-α * ((-z).toNat : ℝ) - (z.toNat : ℝ))) := by
  let g : ℤ → ℝ := fun z ↦ q ^ (-α * ((-z).toNat : ℝ) - (z.toNat : ℝ))
  change Summable g
  rw [← intSumEquiv.summable_iff]
  refine Summable.sum (g ∘ intSumEquiv) ?_ ?_
  · have hqinv : 0 ≤ q⁻¹ ∧ q⁻¹ < 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ hq⟩
    refine (summable_geometric_of_lt_one hqinv.1 hqinv.2).congr fun k ↦ ?_
    simp only [Function.comp_apply, intSumEquiv, g, Equiv.coe_fn_mk]
    have hneg : (-(k : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hneg, Int.toNat_natCast, Nat.cast_zero, mul_zero, zero_sub, ← Real.rpow_natCast,
      ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · have hr_pos : 0 ≤ q ^ (-α) := Real.rpow_nonneg (by positivity) _
    have hr_lt : q ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hα)
    refine ((summable_geometric_of_lt_one hr_pos hr_lt).mul_left (q ^ (-α))).congr fun k ↦ ?_
    simp only [Function.comp_apply, intSumEquiv, g, Equiv.coe_fn_mk]
    have hpos : (-(k + 1 : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have hneg : (-(-(k + 1 : ℤ))).toNat = k + 1 := by omega
    rw [hpos, hneg, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      ← Real.rpow_natCast (q ^ (-α)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1; ring

private lemma summable_prod_fin_int {g : ℤ → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hg : Summable g) :
    ∀ n : ℕ, Summable (fun h : Fin n → ℤ ↦ ∏ i : Fin n, g (h i))
  | 0 => Summable.of_finite
  | n + 1 => by
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      { toFun := fun h ↦ (h 0, fun i ↦ h i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun h ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.summable_iff]
    change Summable (fun p : ℤ × (Fin n → ℤ) ↦ ∏ i : Fin (n + 1), g (e.symm p i))
    have heq : (fun p : ℤ × (Fin n → ℤ) ↦ ∏ i : Fin (n + 1), g (e.symm p i)) =
        fun p ↦ g p.1 * ∏ i : Fin n, g (p.2 i) := by
      ext ⟨z, h'⟩; simp [e, Fin.prod_univ_succ]
    rw [heq]
    exact Summable.mul_of_nonneg hg (summable_prod_fin_int hg_nn hg n) hg_nn
      (fun h' ↦ Finset.prod_nonneg fun i _ ↦ hg_nn (h' i))

private lemma ennreal_tsum_ofReal_lt_top {α : Type*} {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf : Summable f) : (∑' x : α, ENNReal.ofReal (f x)) < ⊤ := by
  rw [tsum_eq_iSup_sum]
  refine lt_of_le_of_lt (iSup_le fun s ↦ ?_) (ENNReal.ofReal_lt_top (r := ∑' x, f x))
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf_nn x]
  exact ENNReal.ofReal_le_ofReal (hf.sum_le_tsum s (fun x _ ↦ hf_nn x))

private lemma integrable_siegelIntegrand_basis [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (t : Fin (n + 1)) (B : symSubmodule F n)
    {s : ℂ} (hs : (n : ℝ) < s.re) :
    Integrable (siegelIntegrand ψ (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t :
      GLSymplectic (Fin n) F → ℂ) B) (symAddHaar F n) := by
  classical
  let f := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ)
  have hf_mem := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t).2
  refine ⟨(continuous_siegelIntegrand hψ hf_mem B).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← setLIntegral_univ,
    ← setLIntegral_congr (set_univ_ae_nondegSymSet n)]
  obtain ⟨δ, hδ⟩ := exists_nonsquare_unit h2u
  obtain ⟨ϖ, hϖu⟩ := TauCeti.exists_isUniformizer (K := F)
  have hϖ := (TauCeti.isUniformizer_def ϖ).mp hϖu
  rw [nondegSymSet_eq_iUnion_iwahoriOrbitSet h2u hδ hϖ n]
  let Idx := {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
    IsIwahoriRepIndex δ p.1 p.2.1 p.2.2}
  let O : Idx → Set (symSubmodule F n) := fun idx ↦ iwahoriOrbitSet F n (iwahoriRepSym ϖ idx.2)
  have : Countable Idx := countable_iwahoriRepIndex δ
  have hdisj : Pairwise (Function.onFun Disjoint O) := fun a b hab ↦ by
    rcases disjoint_or_eq_iwahoriOrbitSet (iwahoriRepSym ϖ a.2) (iwahoriRepSym ϖ b.2) with
      hd | heq
    · exact hd
    · obtain ⟨h1, h2, h3⟩ := iwahoriRepIndex_unique_of_iwahoriOrbitSet_eq h2u hδ hϖ a.2 b.2 heq
      exact absurd (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))) hab
  rw [MeasureTheory.lintegral_iUnion
    (fun idx ↦ (isOpen_iwahoriOrbitSet h2u (iwahoriRepSym_mem_nondegSymSet ϖ idx.2)).measurableSet)
    hdisj]
  set q : ℕ := Nat.card 𝓀[F]
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (Finite.one_lt_card : 1 < q)
  have hq_pos : (0 : ℝ) < q := by positivity
  have h1q_pos : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq_gt)
  have h1q_le : 1 - (q : ℝ)⁻¹ ≤ 1 := sub_le_self 1 (by positivity)
  have hα_pos : 0 < s.re - (n : ℝ) := sub_pos.mpr hs
  let g₁ : ℤ → ℝ := fun z ↦ (q : ℝ) ^ (-(s.re - (n : ℝ)) * ((-z).toNat : ℝ) - (z.toNat : ℝ))
  have hg₁_nn : ∀ z, 0 ≤ g₁ z := fun z ↦ Real.rpow_nonneg hq_pos.le _
  have hg₁_sum : Summable g₁ := summable_geom_int hq_gt hα_pos
  have hprod_sum := summable_prod_fin_int hg₁_nn hg₁_sum n
  let C₀ : ℝ := (1 - (q : ℝ)⁻¹) ^ (-(n : ℤ)) * (q : ℝ) ^ (n * (n - 1) / 2 : ℕ) *
    (matrixAddHaar F n).real (iwahoriSet F n)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hmat_fin : matrixAddHaar F n (iwahoriSet F n) < ⊤ :=
    (isCompact_iwahoriSet F n).measure_lt_top
  have hmat_eq : matrixAddHaar F n (iwahoriSet F n) =
      ENNReal.ofReal ((matrixAddHaar F n).real (iwahoriSet F n)) :=
    (ENNReal.ofReal_toReal hmat_fin.ne).symm
  have hen_eq (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
    rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; congr 1
  have horb_le (idx : Idx) :
      ∫⁻ X in O idx, ‖siegelIntegrand ψ f B X‖ₑ ∂(symAddHaar F n) ≤
        ENNReal.ofReal (C₀ * ∏ i : Fin n, g₁ (idx.1.2.1 i)) := by
    rcases idx with ⟨⟨σ, h, ε⟩, h_idx⟩
    dsimp only at h_idx
    have hnorm_on (X : symSubmodule F n) (hX : X ∈ O ⟨(σ, h, ε), h_idx⟩) :
        ‖siegelIntegrand ψ f B X‖ ≤
          (q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ)) := by
      obtain ⟨γ, _, rfl⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp hX
      rw [siegelIntegrand_def, norm_mul, (isSmoothUnitaryAddChar_iff.mp hψ).2.1 _, mul_one]
      have hf_eq := parahoricSubspace_J_unip_symCongr hf_mem γ (iwahoriRepSym ϖ h_idx)
      dsimp only [f] at hf_eq ⊢
      rw [hf_eq, siegelUnipUpper_iwahoriRepSym,
        siegelBasisFun_J_unip_iwahoriRepSym h2u ω hω s t hϖ h_idx]
      split_ifs with ht
      · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_quadChar_eq_one hω, one_pow, one_mul,
          norm_zpow, norm_quadChar_eq_one hω, _root_.one_zpow, one_mul, norm_prod,
          Finset.prod_congr rfl (fun i _ ↦ norm_quadChar_eq_one hω _),
          Finset.prod_const_one, one_mul,
          show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
        simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
        have hsum_neg : ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i : ℤ) : ℝ) =
            -(∑ i : Fin n, ((-h i).toNat : ℝ)) := by
          rw [Int.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : h i < 0
          · rw [ite_eq_left hi]; exact_mod_cast (by omega : h i = -((-h i).toNat : ℤ))
          · rw [ite_eq_right hi, show (-h i).toNat = 0 by omega]; simp
        rw [hsum_neg, mul_neg, neg_mul]
      · rw [norm_zero]; exact Real.rpow_nonneg hq_pos.le _
    have hlint_le : ∫⁻ X in O ⟨(σ, h, ε), h_idx⟩, ‖siegelIntegrand ψ f B X‖ₑ ∂(symAddHaar F n) ≤
        ENNReal.ofReal ((q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ))) *
          symAddHaar F n (O ⟨(σ, h, ε), h_idx⟩) := by
      calc ∫⁻ X in O ⟨(σ, h, ε), h_idx⟩, ‖siegelIntegrand ψ f B X‖ₑ ∂(symAddHaar F n)
          ≤ ∫⁻ _ in O ⟨(σ, h, ε), h_idx⟩,
              ENNReal.ofReal ((q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ)))
              ∂(symAddHaar F n) :=
            setLIntegral_mono'
              (isOpen_iwahoriOrbitSet h2u (iwahoriRepSym_mem_nondegSymSet ϖ h_idx)).measurableSet
              fun X hX ↦ by rw [hen_eq]; exact ENNReal.ofReal_le_ofReal (hnorm_on X hX)
        _ = ENNReal.ofReal ((q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ))) *
              symAddHaar F n (O ⟨(σ, h, ε), h_idx⟩) := by rw [setLIntegral_const]
    rw [show O ⟨(σ, h, ε), h_idx⟩ = iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) from rfl,
      symAddHaar_iwahoriOrbitSet_iwahoriRepSym h2u hϖ h_idx, hmat_eq,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _)] at hlint_le
    refine hlint_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ iwahoriFixedCount σ := one_le_pow₀ (by norm_num)
    have hc2_le : iwahoriPairCount σ ≤ n := by
      have hsum := iwahoriFixedCount_add_two_mul_iwahoriPairCount
        (isIwahoriRepIndex_iff.mp h_idx).1
      omega
    have h1q_ge : (1 - (q : ℝ)⁻¹) ^ n ≤ (1 - (q : ℝ)⁻¹) ^ iwahoriPairCount σ :=
      pow_le_pow_of_le_one h1q_pos.le h1q_le hc2_le
    have hpref : ((2 : ℝ) ^ iwahoriFixedCount σ *
        (1 - (q : ℝ)⁻¹) ^ iwahoriPairCount σ)⁻¹ ≤ (1 - (q : ℝ)⁻¹) ^ (-(n : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_le_inv₀ (by positivity) (by positivity)]
      exact (le_mul_of_one_le_left (by positivity) h2_ge).trans
        (mul_le_mul_of_nonneg_left h1q_ge (by positivity))
    have hexp_bound : -s.re * (∑ i : Fin n, ((-h i).toNat : ℝ)) +
        (-(iwahoriDensityExponent σ h : ℝ)) ≤
        (n * (n - 1) / 2 : ℕ) +
          ∑ i : Fin n, (-(s.re - (n : ℝ)) * ((-h i).toNat : ℝ) - ((h i).toNat : ℝ)) := by
      have hcd : -iwahoriDensityExponent σ h ≤ ((n * (n - 1) / 2 : ℕ) : ℤ) +
          -(∑ p : UpperIdx n, min (h p.1.1) (h p.1.2)) := by
        rw [iwahoriDensityExponent_def]; omega
      have hcd_r : -(iwahoriDensityExponent σ h : ℝ) ≤
          (n * (n - 1) / 2 : ℕ) +
            ∑ i : Fin n, ((n : ℝ) * ((-h i).toNat : ℝ) - ((h i).toNat : ℝ)) := by
        have h1 : -iwahoriDensityExponent σ h ≤ ((n * (n - 1) / 2 : ℕ) : ℤ) +
            ∑ i : Fin n, ((n : ℤ) * ((-h i).toNat : ℤ) - ((h i).toNat : ℤ)) := by
          refine hcd.trans ?_; gcongr; exact neg_sum_min_upperIdx_le n h
        have h2 := Int.cast_le (R := ℝ).mpr h1
        push_cast at h2
        exact h2
      have hsum_eq : -s.re * (∑ i : Fin n, ((-h i).toNat : ℝ)) +
          ∑ i : Fin n, ((n : ℝ) * ((-h i).toNat : ℝ) - ((h i).toNat : ℝ)) =
          ∑ i : Fin n, (-(s.re - (n : ℝ)) * ((-h i).toNat : ℝ) - ((h i).toNat : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      linarith
    have hpow_le : (q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ)) *
        ((q : ℝ) ^ iwahoriDensityExponent σ h)⁻¹ ≤
        (q : ℝ) ^ (n * (n - 1) / 2 : ℕ) * ∏ i : Fin n, g₁ (h i) := by
      rw [← Real.rpow_intCast, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
      have hprod_eq : ∏ i : Fin n, g₁ (h i) =
          (q : ℝ) ^ ∑ i : Fin n, (-(s.re - (n : ℝ)) * ((-h i).toNat : ℝ) - ((h i).toNat : ℝ)) := by
        dsimp [g₁]
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hq_pos]
      rw [hprod_eq, ← Real.rpow_natCast, ← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq_gt.le hexp_bound
    have hdens_inv : ((2 : ℝ) ^ iwahoriFixedCount σ * (1 - (q : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (q : ℝ) ^ iwahoriDensityExponent σ h)⁻¹ =
        ((2 : ℝ) ^ iwahoriFixedCount σ * (1 - (q : ℝ)⁻¹) ^ iwahoriPairCount σ)⁻¹ *
          ((q : ℝ) ^ iwahoriDensityExponent σ h)⁻¹ := by
      rw [mul_inv]
    rw [← mul_assoc]
    calc (q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ)) *
          ((2 : ℝ) ^ iwahoriFixedCount σ * (1 - (q : ℝ)⁻¹) ^ iwahoriPairCount σ *
            (q : ℝ) ^ iwahoriDensityExponent σ h)⁻¹ *
          (matrixAddHaar F n).real (iwahoriSet F n)
        = ((2 : ℝ) ^ iwahoriFixedCount σ * (1 - (q : ℝ)⁻¹) ^ iwahoriPairCount σ)⁻¹ *
            ((q : ℝ) ^ (-s.re * ∑ i : Fin n, ((-h i).toNat : ℝ)) *
              ((q : ℝ) ^ iwahoriDensityExponent σ h)⁻¹) *
            (matrixAddHaar F n).real (iwahoriSet F n) := by rw [hdens_inv]; ring
      _ ≤ (1 - (q : ℝ)⁻¹) ^ (-(n : ℤ)) *
            ((q : ℝ) ^ (n * (n - 1) / 2 : ℕ) * ∏ i : Fin n, g₁ (h i)) *
            (matrixAddHaar F n).real (iwahoriSet F n) := by
          gcongr
      _ = C₀ * ∏ i : Fin n, g₁ (h i) := by dsimp [C₀]; ring
  let J := Equiv.Perm (Fin n) × (Fin n → Bool) × (Fin n → ℤ)
  let emb : Idx → J := fun idx ↦ (idx.1.1, (fun i ↦ decide (idx.1.2.2 i = 1)), idx.1.2.1)
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    apply Subtype.ext
    refine Prod.ext (congrArg (fun x : J ↦ x.1) hab)
      (Prod.ext (congrArg (fun x : J ↦ x.2.2) hab) (funext fun i ↦ ?_))
    have hbi := congrArg (fun x : J ↦ x.2.1 i) hab
    rcases (isIwahoriRepIndex_iff.mp a.2).2.2.1 i with ha1 | haδ <;>
      rcases (isIwahoriRepIndex_iff.mp b.2).2.2.1 i with hb1 | hbδ
    · rw [ha1, hb1]
    · by_cases hδ1 : δ = 1
      · rw [ha1, hbδ, hδ1]
      · simp [emb, ha1, hbδ, hδ1] at hbi
    · by_cases hδ1 : δ = 1
      · rw [haδ, hb1, hδ1]
      · simp [emb, haδ, hb1, hδ1] at hbi
    · rw [haδ, hbδ]
  let F_J : J → ℝ := fun p ↦ C₀ * ∏ i : Fin n, g₁ (p.2.2 i)
  have hF_J_nn : ∀ p : J, 0 ≤ F_J p := fun p ↦
    mul_nonneg hC₀_nn (Finset.prod_nonneg fun i _ ↦ hg₁_nn _)
  have hF_J_sum : Summable F_J := by
    let eJ : J ≃ (Equiv.Perm (Fin n) × (Fin n → Bool)) × (Fin n → ℤ) :=
      { toFun := fun p ↦ ((p.1, p.2.1), p.2.2)
        invFun := fun q ↦ (q.1.1, q.1.2, q.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← eJ.symm.summable_iff]
    exact (summable_prod_of_nonneg fun q ↦ hF_J_nn (eJ.symm q)).mpr
      ⟨fun _ ↦ hprod_sum.mul_left C₀, Summable.of_finite⟩
  calc ∑' idx : Idx, ∫⁻ X in O idx, ‖siegelIntegrand ψ f B X‖ₑ ∂(symAddHaar F n)
      ≤ ∑' idx : Idx, ENNReal.ofReal (F_J (emb idx)) := tsum_le_tsum horb_le
    _ ≤ ∑' p : J, ENNReal.ofReal (F_J p) :=
        tsum_comp_le_tsum_of_injective hemb_inj (fun p ↦ ENNReal.ofReal (F_J p))
    _ < ⊤ := ennreal_tsum_ofReal_lt_top hF_J_nn hF_J_sum

/-- **Remark 2.1 (`main.tex:323-326`, Formalization Note #1)**: for every $n \in \mathbb{N}$,
$\varphi \in I_n(\omega, s - (n+1)/2)^{\Gamma, \omega}$, and $B \in \mathrm{Sym}_n(F)$,
`siegelIntegrand` is integrable on $\mathrm{Sym}_n(F)$ whenever $\mathrm{Re}(s) > n$. -/
theorem integrable_siegelIntegrand_of_re_gt [MeasurableSpace F] [BorelSpace F]
    {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ} {hω : ∀ x : Fˣ, ω x ^ 2 = 1}
    {s : ℂ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {φ : GLSymplectic (Fin n) F → ℂ}
    (hφ : φ ∈ parahoricSubspace h2u n ω hω (s - ((n : ℂ) + 1) / 2))
    (B : symSubmodule F n) (hs : (n : ℝ) < s.re) :
    Integrable (siegelIntegrand ψ φ B) (symAddHaar F n) := by
  let g : parahoricSubspace h2u n ω hω (s - ((n : ℂ) + 1) / 2) := ⟨φ, hφ⟩
  have hg_mem : g ∈ Submodule.span ℂ
      (Set.range (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2))) := by
    rw [span_range_siegelBasisFun]; exact Submodule.mem_top
  change Integrable (siegelIntegrand ψ (g : GLSymplectic (Fin n) F → ℂ) B) (symAddHaar F n)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg_mem
  · rintro _ ⟨t, rfl⟩
    exact integrable_siegelIntegrand_basis h2u hψ ω hω t B hs
  · have hz : siegelIntegrand ψ ((0 : parahoricSubspace h2u n ω hω (s - ((n : ℂ) + 1) / 2)) :
        GLSymplectic (Fin n) F → ℂ) B = 0 := by
      ext X; simp [siegelIntegrand_def]
    rw [hz]; exact integrable_zero _ _ _
  · intro x y _ _ hx hy
    have hfun : siegelIntegrand ψ ((x + y : parahoricSubspace h2u n ω hω _) :
        GLSymplectic (Fin n) F → ℂ) B =
        siegelIntegrand ψ (x : GLSymplectic (Fin n) F → ℂ) B +
          siegelIntegrand ψ (y : GLSymplectic (Fin n) F → ℂ) B := by
      ext X; simp [siegelIntegrand_def, add_mul]
    rw [hfun]; exact hx.add hy
  · intro c x _ hx
    have hfun : siegelIntegrand ψ ((c • x : parahoricSubspace h2u n ω hω _) :
        GLSymplectic (Fin n) F → ℂ) B =
        c • siegelIntegrand ψ (x : GLSymplectic (Fin n) F → ℂ) B := by
      ext X; simp [siegelIntegrand_def, mul_assoc]
    rw [hfun]; exact hx.smul c

/-- Agreement of `siegelSeriesIntegral` with `siegelBochnerIntegral` for $\mathrm{Re}(s) > n$. -/
theorem siegelSeriesIntegral_eq_bochner_of_re_gt [MeasurableSpace F] [BorelSpace F]
    {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ} {hω : ∀ x : Fˣ, ω x ^ 2 = 1}
    {s : ℂ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {φ : GLSymplectic (Fin n) F → ℂ}
    (hφ : φ ∈ parahoricSubspace h2u n ω hω (s - ((n : ℂ) + 1) / 2))
    (B : symSubmodule F n) (hs : (n : ℝ) < s.re) :
    siegelSeriesIntegral ψ φ B = siegelBochnerIntegral ψ φ B :=
  siegelSeriesIntegral_eq_bochner_of_integrable
    (integrable_siegelIntegrand_of_re_gt hψ hφ B hs)

/-- Agreement of $S_t(B, s)^\omega$ with the full Bochner integral for $\mathrm{Re}(s) > n$. -/
theorem siegelSeries_eq_bochner_of_re_gt [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (t : Fin (n + 1))
    (B : symSubmodule F n) {s : ℂ} (hs : (n : ℝ) < s.re) :
    siegelSeries h2u ψ ω hω t B s = siegelBochnerIntegral ψ
      (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ) B := by
  rw [siegelSeries_def]
  exact siegelSeriesIntegral_eq_bochner_of_re_gt hψ
    (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t).2 B hs

/-- Unconditional integrability of `siegelIntegrand` for $\varphi = f_n$ across all
$s \in \mathbb{C}$ and $B \in \mathrm{Sym}_n(F)$. -/
theorem integrable_siegelIntegrand_last [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (B : symSubmodule F n) (s : ℂ) :
    Integrable (siegelIntegrand ψ (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2)
      ⟨n, Nat.lt_succ_self n⟩ : GLSymplectic (Fin n) F → ℂ) B) (symAddHaar F n) := by
  let f := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) ⟨n, Nat.lt_succ_self n⟩ :
    GLSymplectic (Fin n) F → ℂ)
  have hf_mem := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) ⟨n, Nat.lt_succ_self n⟩).2
  have hind : Integrable ((symLattice F n 0).indicator (siegelIntegrand ψ f B))
      (symAddHaar F n) := by
    rw [integrable_indicator_iff (isOpen_symLattice F n 0).measurableSet]
    simpa only [Nat.cast_zero, neg_zero] using integrableOn_symLattice_siegelIntegrand hψ
      (mem_inducedSpace_iff.mp (mem_parahoricSubspace_iff.mp hf_mem).1).1 B 0
  obtain ⟨δ, hδ⟩ := exists_nonsquare_unit h2u
  obtain ⟨ϖ, hϖu⟩ := TauCeti.exists_isUniformizer (K := F)
  have hϖ := (TauCeti.isUniformizer_def ϖ).mp hϖu
  refine hind.congr ?_
  filter_upwards [symAddHaar_compl_nondegSymSet_ae n] with X hX_nd
  by_cases hX0 : X ∈ symLattice F n 0
  · exact Set.indicator_of_mem hX0 _
  · rw [Set.indicator_of_notMem hX0]
    obtain ⟨σ, h, ε, h_idx, horb⟩ := exists_iwahoriRepIndex h2u hδ hϖ hX_nd
    obtain ⟨γ, _, rfl⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp horb
    have hS0 : ¬ ∀ i : Fin n, 0 ≤ h i := fun hh ↦ by
      have hrep0 : iwahoriRepSym ϖ h_idx ∈ symLattice F n 0 := by
        rw [mem_symLattice_iff, mem_matrixLattice_iff]; intro i j
        simp only [coe_iwahoriRepSym, iwahoriRepMat_apply]; split_ifs
        · exact (coe_unit_mul_zpow_mem_valuationBall_iff_local hϖ (ε i) (h i) 0).mpr (hh i)
        · exact zero_mem_valuationBall 0
      exact hX0 (symCongr_mem_symLattice_iff_local γ 0 _ hrep0)
    push Not at hS0
    obtain ⟨i₀, hi₀⟩ := hS0
    have hlt : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card < n :=
      (Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ not_le.mpr hi₀
        (Finset.mem_filter.mp (hsub (Finset.mem_univ i₀))).2⟩).trans_eq (Finset.card_fin n)
    have hf0 : f (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
        siegelUnipUpper ((symCongr (γ.val.map (algebraMap 𝒪[F] F))
          (iwahoriRepSym ϖ h_idx) : symSubmodule F n) : Matrix (Fin n) (Fin n) F)
          (isSymm_coe _)) = 0 := by
      dsimp only [f]
      rw [parahoricSubspace_J_unip_symCongr hf_mem γ (iwahoriRepSym ϖ h_idx),
        siegelUnipUpper_iwahoriRepSym]
      exact (siegelBasisFun_J_unip_iwahoriRepSym h2u ω hω s ⟨n, Nat.lt_succ_self n⟩ hϖ h_idx).trans
        (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm (ne_of_lt hlt)))
    symm; simp only [siegelIntegrand_def]; change f _ * _ = 0; rw [hf0, zero_mul]

/-- Unconditional Bochner integral agreement $S_n(B, s)^\omega = \int_{\mathrm{Sym}_n(F)} \cdots$
across all $s \in \mathbb{C}$ and $B \in \mathrm{Sym}_n(F)$. -/
theorem siegelSeries_last_eq_bochner [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (B : symSubmodule F n) (s : ℂ) :
    siegelSeries h2u ψ ω hω ⟨n, Nat.lt_succ_self n⟩ B s = siegelBochnerIntegral ψ
      (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) ⟨n, Nat.lt_succ_self n⟩ :
        GLSymplectic (Fin n) F → ℂ) B := by
  rw [siegelSeries_def]
  exact siegelSeriesIntegral_eq_bochner_of_integrable
    (integrable_siegelIntegrand_last h2u hψ ω hω B s)

end IntegrabilityAndBochner

/-- **Counterexample for Remark 2.1 (`main.tex:323-326`, Formalization Note #1):** over
$\mathbb{Q}_3$ with $n = 1$, $t = 0$, $s = 1/2$ ($\mathrm{Re}(s) > 0$),
$\psi = \mathrm{padicNegStdAddChar}\, 3$, $\pi = 3$, $\omega = \chi$, and $B = (1)$,
`siegelIntegrand` is not integrable on $\mathrm{Sym}_1(\mathbb{Q}_3)$. -/
theorem not_integrable_siegelIntegrand_padicThree :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let ω := ramifiedQuadChar h2u ϖ
    let hω := ramifiedQuadChar_sq h2u ϖ
    let φ := (siegelBasisFun h2u 1 ω hω ((1 / 2 : ℂ) - ((1 : ℂ) + 1) / 2)
      ⟨0, Nat.zero_lt_succ 1⟩ : GLSymplectic (Fin 1) ℚ_[3] → ℂ)
    let B : symSubmodule ℚ_[3] 1 := symDiagonal fun _ : Fin 1 ↦ (1 : ℚ_[3])
    (0 : ℝ) < (1 / 2 : ℂ).re ∧
      ¬ Integrable (siegelIntegrand (padicNegStdAddChar 3) φ B) (symAddHaar ℚ_[3] 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
  have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  dsimp only
  refine ⟨by norm_num, fun hint ↦ ?_⟩
  let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  let ω := ramifiedQuadChar h2u ϖ
  let hω := ramifiedQuadChar_sq h2u ϖ
  let s : ℂ := 1 / 2
  let φ := (siegelBasisFun h2u 1 ω hω (s - ((1 : ℂ) + 1) / 2)
    ⟨0, Nat.zero_lt_succ 1⟩ : GLSymplectic (Fin 1) ℚ_[3] → ℂ)
  let B : symSubmodule ℚ_[3] 1 := symDiagonal fun _ : Fin 1 ↦ (1 : ℚ_[3])
  have hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
  have hf_mem := (siegelBasisFun h2u 1 ω hω (s - ((1 : ℂ) + 1) / 2) ⟨0, Nat.zero_lt_succ 1⟩).2
  have hϖ := (TauCeti.isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self 3)
  let hk (k : ℕ) : Fin 1 → ℤ := fun _ ↦ -((k + 1 : ℕ) : ℤ)
  have hidx (k : ℕ) : IsIwahoriRepIndex (1 : 𝒪[ℚ_[3]]ˣ) (1 : Equiv.Perm (Fin 1)) (hk k)
      (fun _ ↦ 1) := isIwahoriRepIndex_iff.mpr
    ⟨mul_one 1, fun _ ↦ rfl, fun _ ↦ .inl rfl, fun i hi ↦ (hi rfl).elim⟩
  let O (k : ℕ) : Set (symSubmodule ℚ_[3] 1) :=
    iwahoriOrbitSet ℚ_[3] 1 (iwahoriRepSym ϖ (hidx k))
  have hdisj : Pairwise (Function.onFun Disjoint O) := fun a b hab ↦ by
    rcases disjoint_or_eq_iwahoriOrbitSet (iwahoriRepSym ϖ (hidx a))
        (iwahoriRepSym ϖ (hidx b)) with hd | heq
    · exact hd
    · have hmem : iwahoriRepSym ϖ (hidx b) ∈ iwahoriOrbitSet ℚ_[3] 1
          (iwahoriRepSym ϖ (hidx a)) :=
        heq ▸ self_mem_iwahoriOrbitSet (iwahoriRepSym ϖ (hidx b))
      obtain ⟨γ, hγ, hcongr⟩ := mem_iwahoriOrbitSet_iff.mp hmem
      have hh := (iwahoriRepIndex_perm_exp_unique hϖ (hidx a) (hidx b) hγ hcongr).2
      have h0 := congrFun hh 0
      dsimp only [hk] at h0
      exact absurd (by omega) hab
  have hmeas (k : ℕ) : MeasurableSet (O k) :=
    (isOpen_iwahoriOrbitSet h2u (iwahoriRepSym_mem_nondegSymSet ϖ (hidx k))).measurableSet
  have hfin : ∫⁻ X in ⋃ k : ℕ, O k,
      ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ ∂(symAddHaar ℚ_[3] 1) < ⊤ :=
    (setLIntegral_le_lintegral _ _).trans_lt hint.2
  rw [MeasureTheory.lintegral_iUnion hmeas hdisj] at hfin
  have hen_eq (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
    rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; congr 1
  have horb_ge (k : ℕ) : ENNReal.ofReal (1 / 3 : ℝ) ≤
      ∫⁻ X in O k, ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ ∂(symAddHaar ℚ_[3] 1) := by
    have hconst (X : symSubmodule ℚ_[3] 1) (hX : X ∈ O k) :
        ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ =
          ENNReal.ofReal ((3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2)) := by
      rw [hen_eq]; congr 1
      obtain ⟨γ, _, rfl⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp hX
      rw [siegelIntegrand_def, norm_mul, (isSmoothUnitaryAddChar_iff.mp hψ).2.1 _, mul_one]
      have hf_eq := parahoricSubspace_J_unip_symCongr hf_mem γ (iwahoriRepSym ϖ (hidx k))
      dsimp only [φ] at hf_eq ⊢
      have hbf := siegelBasisFun_J_unip_iwahoriRepSym h2u ω hω s ⟨0, Nat.zero_lt_succ 1⟩ hϖ (hidx k)
      have hs_cast : (siegelBasisFun h2u 1 ω hω (s - ((1 : ℂ) + 1) / 2)
          ⟨0, Nat.zero_lt_succ 1⟩ : GLSymplectic (Fin 1) ℚ_[3] → ℂ) =
        (siegelBasisFun h2u 1 ω hω (s - (((1 : ℕ) : ℂ) + 1) / 2)
          ⟨0, Nat.zero_lt_succ 1⟩ : GLSymplectic (Fin 1) ℚ_[3] → ℂ) :=
        congrArg (fun z : ℂ ↦ (siegelBasisFun h2u 1 ω hω z ⟨0, Nat.zero_lt_succ 1⟩ :
          GLSymplectic (Fin 1) ℚ_[3] → ℂ)) (by norm_num)
      rw [hf_eq, siegelUnipUpper_iwahoriRepSym, hs_cast, hbf]
      have hcard0 : (Finset.univ.filter fun i : Fin 1 ↦ 0 ≤ hk k i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; dsimp only [hk]; omega
      rw [ite_eq_left hcard0.symm, norm_mul, norm_mul, norm_mul, norm_pow,
        norm_quadChar_eq_one hω, one_pow, one_mul, norm_zpow, norm_quadChar_eq_one hω,
        _root_.one_zpow, one_mul, norm_prod,
        Finset.prod_congr rfl (fun i _ ↦ norm_quadChar_eq_one hω _),
        Finset.prod_const_one, one_mul, Padic.natCard_residueField,
        show ((3 : ℕ) : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ hk k i < 0), hk k i =
          -((k + 1 : ℕ) : ℤ) := by
        rw [Finset.filter_true_of_mem (fun i _ ↦ by dsimp [hk]; omega)]
        simp [hk]
      rw [hsum_eq]
      simp only [s, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
      congr 1; push_cast; ring
    have hset : ∫⁻ X in O k, ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ ∂(symAddHaar ℚ_[3] 1) =
        ENNReal.ofReal ((3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2)) * symAddHaar ℚ_[3] 1 (O k) := by
      rw [setLIntegral_congr_fun (hmeas k) hconst, setLIntegral_const]
    rw [hset]
    dsimp only [O]
    rw [symAddHaar_iwahoriOrbitSet_iwahoriRepSym h2u hϖ (hidx k)]
    have hdens_exp : iwahoriDensityExponent (1 : Equiv.Perm (Fin 1)) (hk k) =
        -((k + 1 : ℕ) : ℤ) := by
      rw [iwahoriDensityExponent_def, iwahoriExpInvCount_const, iwahoriPermInvCount_one,
        iwahoriPairCount_one]
      have hmin : ∑ p : UpperIdx 1, min (hk k p.1.1) (hk k p.1.2) = -((k + 1 : ℕ) : ℤ) := by
        simp only [hk, min_self, Finset.sum_const, Finset.card_univ, card_upperIdx]
        norm_num
      rw [hmin]; simp
    have hmat : matrixAddHaar ℚ_[3] 1 (iwahoriSet ℚ_[3] 1) = ENNReal.ofReal (2 / 3 : ℝ) := by
      rw [matrixAddHaar_iwahoriSet, Padic.natCard_residueField]
      have h3 : (((3 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (3⁻¹ : ℝ) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      rw [h3, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [Padic.natCard_residueField, iwahoriFixedCount_one, iwahoriPairCount_one, hdens_exp, hmat,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_one, pow_zero, mul_one, _root_.zpow_neg, mul_inv, inv_inv, zpow_natCast,
      Nat.cast_ofNat, ← Real.rpow_natCast (3 : ℝ) (k + 1)]
    push_cast
    have hmul : (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
        ((2 : ℝ)⁻¹ * (3 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (2 / 3 : ℝ)) =
        (1 / 3 : ℝ) * (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
      rw [mul_comm (2 : ℝ)⁻¹, mul_assoc ((3 : ℝ) ^ _), ← mul_assoc ((3 : ℝ) ^ (-_ / 2)),
        ← Real.rpow_add (by norm_num)]
      have hexp : -((k + 1 : ℕ) : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) / 2 := by ring
      rw [hexp]; ring
    push_cast at hmul
    rw [hmul]
    exact le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow (by norm_num) (by positivity))
  set M := (∑' k : ℕ, ∫⁻ X in O k,
    ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ ∂(symAddHaar ℚ_[3] 1)).toReal
  let N : ℕ := Nat.floor (3 * M) + 2
  have hsum_le : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 3 : ℝ) ≤
      ∑' k : ℕ, ∫⁻ X in O k, ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ
        ∂(symAddHaar ℚ_[3] 1) := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 3 : ℝ)
        = ∑ _ ∈ Finset.range N, ENNReal.ofReal (1 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ X in O k,
            ‖siegelIntegrand (padicNegStdAddChar 3) φ B X‖ₑ ∂(symAddHaar ℚ_[3] 1) :=
          Finset.sum_le_sum fun k _ ↦ horb_ge k
      _ ≤ _ := sum_le_tsum _
  have hreal_le := ENNReal.toReal_mono hfin.ne hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at hreal_le
  have hfloor : 3 * M < (Nat.floor (3 * M) + 1 : ℝ) :=
    Nat.lt_floor_add_one (3 * M)
  have hN : (N : ℝ) = (Nat.floor (3 * M) : ℝ) + 2 := by push_cast [N]; ring
  linarith

/-! ### Section 2: Partition Bijection and Orbit-Sum Splitting -/

section PartitionBijection

/-- Membership in the foldr-union of a list of finsets is equivalent to membership in some
element block. -/
theorem mem_foldr_union_iff {n : ℕ} (L : List (Finset (Fin n))) (j : Fin n) :
    j ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ l : Fin L.length, j ∈ L[l] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨⟨0, Nat.zero_lt_succ _⟩, ha⟩)
      fun ⟨k, hk⟩ ↦ ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk⟩,
      fun ⟨k, hk⟩ ↦ Fin.cases (fun h0 ↦ Or.inl h0) (fun j hkj ↦ Or.inr ⟨j, hkj⟩) k hk⟩

/-- Membership in the foldr-union of the first `l` blocks `L.take l` is equivalent to membership in
some block `L[k]` with `k.val < l`. -/
theorem mem_foldr_take_iff {n : ℕ} (L : List (Finset (Fin n))) (l : ℕ) (j : Fin n) :
    j ∈ (L.take l).foldr (· ∪ ·) ∅ ↔ ∃ k : Fin L.length, k.val < l ∧ j ∈ L[k] := by
  induction L generalizing l with
  | nil => simp
  | cons a t ih =>
    rcases l with _ | l
    · simp
    · simp only [List.take_succ_cons, List.foldr_cons, Finset.mem_union, ih l]
      refine ⟨fun h ↦ h.elim (fun ha ↦ ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.succ_pos _, ha⟩)
        (fun ⟨k, hkl, hk⟩ ↦ ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, Nat.succ_lt_succ hkl, hk⟩),
        fun ⟨k, hkl, hk⟩ ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact Or.inl hk
      · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hkl, hk⟩

/-- Rewriting `((M.drop k).map f).sum` as a finite sum over `Fin M.length`. -/
theorem sum_map_drop_eq {α : Type*} (M : List α) (f : α → ℕ) (k : ℕ) :
    ((M.drop k).map f).sum = ∑ m : Fin M.length, if k ≤ m.val then f M[m] else 0 := by
  induction M generalizing k with
  | nil => simp
  | cons a t ih =>
    rcases k with _ | k
    · rw [List.drop_zero, List.map_cons, List.sum_cons]
      have ih0 := ih 0; rw [List.drop_zero] at ih0
      rw [ih0]
      simp [Fin.sum_univ_succ]
    · rw [List.drop_succ_cons, ih k]
      simp [Fin.sum_univ_succ]

/-- Exponent tuple $h : \mathrm{Fin}\, n \to \mathbb{Z}$ reconstructed from an ordered partition
$L = (I_0, \dots, I_r)$ and step vector $\nu : \mathrm{Fin}\, L.\mathrm{length} \to \mathbb{Z}$ via
$h_i = \sum_{m \le l} \nu_m$ for $i \in I_l$. -/
noncomputable def lnToH {n : ℕ} (L : List (Finset (Fin n))) (ν : Fin L.length → ℤ)
    (i : Fin n) : ℤ :=
  ∑ l : Fin L.length, if i ∈ L[l] then (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) else 0

/-- Defining formula for `lnToH`. -/
theorem lnToH_def {n : ℕ} (L : List (Finset (Fin n))) (ν : Fin L.length → ℤ) (i : Fin n) :
    lnToH L ν i =
      ∑ l : Fin L.length, if i ∈ L[l] then (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) else 0 := by
  rfl

/-- Evaluation of `lnToH L ν i` when `i` belongs to block `L[l]` of a $\sigma$-partition. -/
theorem lnToH_of_mem {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) (ν : Fin L.length → ℤ) {l : Fin L.length} {i : Fin n}
    (hi : i ∈ L[l]) :
    lnToH L ν i = ∑ m ∈ Finset.univ.filter (· ≤ l), ν m := by
  rw [lnToH_def, Finset.sum_eq_single l]
  · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot
  · intro l' _ hne
    have hdisj := List.pairwise_iff_getElem.mp ((isSigmaPartition_def σ L).mp hL).2.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hnot : i ∉ L[l'] :=
        Finset.disjoint_right.mp (hdisj l'.val l.val l'.isLt l.isLt hlt) hi
      exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
    · have hnot : i ∉ L[l'] :=
        Finset.disjoint_left.mp (hdisj l.val l'.val l.isLt l'.isLt hgt) hi
      exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Inverse map sending an exponent tuple $h : \mathrm{Fin}\, n \to \mathbb{Z}$ to its ordered
level-set partition $L$ and level-step vector $\nu$. -/
noncomputable def hToLN {n : ℕ} (h : Fin n → ℤ) :
    Σ L : List (Finset (Fin n)), (Fin L.length → ℤ) :=
  let L := List.ofFn fun l : Fin (Finset.univ.image h).card ↦ iwahoriLevelPart h l
  ⟨L, fun l ↦ iwahoriLevelStep h (l.cast List.length_ofFn)⟩

/-- Defining formula for `hToLN`. -/
theorem hToLN_def {n : ℕ} (h : Fin n → ℤ) :
    hToLN h =
      let L := List.ofFn fun l : Fin (Finset.univ.image h).card ↦ iwahoriLevelPart h l
      ⟨L, fun l ↦ iwahoriLevelStep h (l.cast List.length_ofFn)⟩ := by
  rfl

private lemma iwahoriSortedValues_mem_local {n : ℕ} (h : Fin n → ℤ)
    (l : Fin (Finset.univ.image h).card) :
    iwahoriSortedValues h l ∈ Finset.univ.image h := by
  rw [iwahoriSortedValues_def]
  exact Finset.orderEmbOfFin_mem (Finset.univ.image h) rfl l

private lemma exists_iwahoriSortedValues_eq_local {n : ℕ} {h : Fin n → ℤ} {x : ℤ}
    (hx : x ∈ Finset.univ.image h) : ∃ l, iwahoriSortedValues h l = x := by
  have hsurj : Finset.univ.image (iwahoriSortedValues h) = Finset.univ.image h :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun l _ ↦ iwahoriSortedValues_mem_local h l)
      (by rw [Finset.card_image_of_injective _ (iwahoriSortedValues h).injective, Finset.card_fin])
  rw [← hsurj] at hx; obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hx; exact ⟨l, hl⟩

private lemma sum_iwahoriLevelStep_prefix_local {n : ℕ} (h : Fin n → ℤ)
    (l₀ : Fin (Finset.univ.image h).card) :
    (∑ l : Fin (Finset.univ.image h).card,
      if l ≤ l₀ then iwahoriLevelStep h l else 0) = iwahoriSortedValues h l₀ := by
  rcases l₀ with ⟨k, hk⟩; induction k with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [iwahoriLevelStep_def]
    · intro b _ hb
      have hlt : (⟨0, hk⟩ : Fin _) < b :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hb (Fin.ext h0))
      simp [Fin.not_le.mpr hlt]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  | succ k ih =>
    have hk0 : k < (Finset.univ.image h).card := by omega
    have hsplit : ∀ l : Fin (Finset.univ.image h).card,
        (if l ≤ ⟨k + 1, hk⟩ then iwahoriLevelStep h l else 0) =
        (if l ≤ ⟨k, hk0⟩ then iwahoriLevelStep h l else 0) +
          (if l = ⟨k + 1, hk⟩ then iwahoriLevelStep h l else 0) := fun l ↦ by
      by_cases hle : l ≤ ⟨k, hk0⟩ <;> by_cases heq : l = ⟨k + 1, hk⟩
      · have : l.val ≤ k := hle; rw [heq] at this; dsimp at this; omega
      · simp [hle, heq, le_trans hle (Fin.mk_le_mk.mpr (Nat.le_succ k))]
      · subst heq; simp [hle]
      · have hnot : ¬ (l ≤ ⟨k + 1, hk⟩) := fun h1 ↦ heq (Fin.ext (by
          have h1' : l.val ≤ k + 1 := h1
          have hle' : ¬ (l.val ≤ k) := hle
          change l.val = k + 1; omega))
        simp [hle, heq, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hk0, Finset.sum_ite_eq']
    simp [iwahoriLevelStep_def]

private lemma heq_fin_fun {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : Fin m₁ → ℤ) (g : Fin m₂ → ℤ)
    (h : ∀ i : Fin m₁, f i = g (i.cast hm)) : HEq f g := by
  subst hm; exact heq_of_eq (funext h)

private lemma iwahoriSortedValues_eq_of_strictMono {n m : ℕ} {h : Fin n → ℤ}
    (lam : Fin m → ℤ) (hlam : StrictMono lam) (himg : Finset.univ.image h = Finset.univ.image lam) :
    ∃ hcard : (Finset.univ.image h).card = m,
      ∀ l : Fin m, iwahoriSortedValues h (l.cast hcard.symm) = lam l := by
  have hcard : (Finset.univ.image h).card = m := by
    rw [himg, Finset.card_image_of_injective _ hlam.injective, Finset.card_fin]
  refine ⟨hcard, fun l ↦ ?_⟩
  let f : Fin m → ℤ := fun k ↦ iwahoriSortedValues h (k.cast hcard.symm)
  have hf_strict : StrictMono f := fun a b hab ↦ (iwahoriSortedValues h).strictMono hab
  have hsurj : Finset.univ.image f = Finset.univ.image lam := by
    rw [← himg]
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun k _ ↦ iwahoriSortedValues_mem_local h _) ?_
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin, hcard]
  have hf_mem : f l ∈ Finset.univ.image lam := hsurj ▸ Finset.mem_image_of_mem f (Finset.mem_univ l)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf_mem
  have hj_lt : (Finset.univ.filter fun k : Fin m ↦ k < j).card =
      (Finset.univ.filter fun k : Fin m ↦ k < l).card := by
    have heq_f : (Finset.univ.filter fun k : Fin m ↦ k < l).card =
        ((Finset.univ.image f).filter fun y : ℤ ↦ y < f l).card :=
      Finset.card_bij (fun k _ ↦ f k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ k),
          hf_strict (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h1 ↦ hf_strict.injective h1)
        (fun y hy ↦ by
          obtain ⟨hy_im, hyl⟩ := Finset.mem_filter.mp hy
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy_im
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_strict.lt_iff_lt.mp hyl⟩, rfl⟩)
    have heq_lam : (Finset.univ.filter fun k : Fin m ↦ k < j).card =
        ((Finset.univ.image lam).filter fun y : ℤ ↦ y < lam j).card :=
      Finset.card_bij (fun k _ ↦ lam k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem lam (Finset.mem_univ k),
          hlam (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h1 ↦ hlam.injective h1)
        (fun y hy ↦ by
          obtain ⟨hy_im, hyj⟩ := Finset.mem_filter.mp hy
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy_im
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam.lt_iff_lt.mp hyj⟩, rfl⟩)
    rw [heq_lam, ← hsurj, hj, ← heq_f]
  have hcard_lt (k : Fin m) : (Finset.univ.filter fun x : Fin m ↦ x < k).card = k.val := by
    trans (Finset.range k.val).card
    · refine Finset.card_bij (fun x _ ↦ x.val)
        (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h1 ↦ Fin.ext h1)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
    · exact Finset.card_range k.val
  rw [hcard_lt j, hcard_lt l] at hj_lt
  have hjl : j = l := Fin.ext hj_lt
  subst hjl; exact hj.symm

/-- Finite set of $t = 0$ contributing exponent tuples $h : \mathrm{Fin}\, n \to \mathbb{Z}$ for
involution $\sigma$ and diagonal valuation $e$. -/
noncomputable def HSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  @Finset.filter _ (fun h ↦ (∀ i : Fin n, h (σ i) = h i) ∧
      ∀ i : Fin n, (σ i ≤ i → -e i - 1 ≤ h i) ∧ (i < σ i → -e i ≤ h i))
    (Classical.decPred _) (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-e i - 1) (-1))

/-- Defining filter formula for `HSet`. -/
theorem HSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ) :
    HSet σ e =
      @Finset.filter _ (fun h ↦ (∀ i : Fin n, h (σ i) = h i) ∧
          ∀ i : Fin n, (σ i ≤ i → -e i - 1 ≤ h i) ∧ (i < σ i → -e i ≤ h i))
        (Classical.decPred _) (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-e i - 1) (-1)) := by
  rfl

/-- Membership characterization for `HSet`. -/
@[simp, grind =]
theorem mem_HSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {e h : Fin n → ℤ} :
    h ∈ HSet σ e ↔ (∀ i : Fin n, h i ≤ -1) ∧ (∀ i : Fin n, h (σ i) = h i) ∧
      ∀ i : Fin n, (σ i ≤ i → -e i - 1 ≤ h i) ∧ (i < σ i → -e i ≤ h i) := by
  classical
  simp only [HSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hcc, hσ, hle⟩ ↦ ⟨fun i ↦ (hcc i).2, hσ, hle⟩, fun ⟨hle1, hσ, hle⟩ ↦
    ⟨fun i ↦ ?_, hσ, hle⟩⟩
  refine ⟨?_, hle1 i⟩
  by_cases hσi : σ i ≤ i
  · exact (hle i).1 hσi
  · linarith [(hle i).2 (lt_of_not_ge hσi)]

/-- Forward membership preservation: `h ∈ HSet σ e` maps into `sigmaPartitions` and `nuIndexSet`. -/
theorem hToLN_mem {n : ℕ} {σ : Equiv.Perm (Fin n)} (_hσ : σ ∈ involutionSet n)
    {e h : Fin n → ℤ} (hh : h ∈ HSet σ e) :
    (hToLN h).1 ∈ sigmaPartitions n σ ∧
      (hToLN h).2 ∈ nuIndexSet σ (hToLN h).1 (hToLN h).1.length e := by
  obtain ⟨hle1, hσh, hle⟩ := mem_HSet_iff.mp hh
  let L := (hToLN h).1
  let ν := (hToLN h).2
  have hL_part : IsSigmaPartition σ L := by
    rw [isSigmaPartition_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hS
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (iwahoriSortedValues_mem_local h l)
      exact ⟨i, mem_iwahoriLevelPart_iff.mpr hi⟩
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [L, hToLN_def, List.getElem_ofFn, mem_iwahoriLevelPart_iff] at hi1 hi2
      have heq := (iwahoriSortedValues h).injective (hi1.symm.trans hi2)
      exact hab.ne (congrArg Fin.val heq)
    · intro S hS i hi
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hS
      rw [mem_iwahoriLevelPart_iff] at hi ⊢
      exact (hσh i).trans hi
    · ext i
      simp only [Finset.mem_univ, iff_true, mem_foldr_union_iff]
      obtain ⟨l, hl⟩ := exists_iwahoriSortedValues_eq_local
        (Finset.mem_image_of_mem h (Finset.mem_univ i))
      exact ⟨⟨l.val, by simp [L, hToLN_def, l.isLt]⟩, by simp [L, hToLN_def, hl]⟩
  refine ⟨mem_sigmaPartitions_iff.mpr hL_part, mem_nuIndexSet_iff.mpr ⟨?_, ?_⟩⟩
  · intro l hl
    let l' : Fin (Finset.univ.image h).card := l.cast List.length_ofFn
    have hl' : 1 ≤ l'.val := hl
    have hlt : (⟨l'.val - 1, by have := l'.isLt; omega⟩ :
        Fin (Finset.univ.image h).card) < l' :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hmono := (iwahoriSortedValues h).strictMono hlt
    have hstep : ν l = iwahoriLevelStep h l' := rfl
    change 0 < ν l
    rw [hstep, iwahoriLevelStep_def, ite_eq_right_iff.mpr fun h0 ↦ by omega]
    omega
  · intro l
    have hsum_eq : ∑ m ∈ Finset.univ.filter (· ≤ l), ν m =
        iwahoriSortedValues h (l.cast List.length_ofFn) := by
      let eL : Fin L.length ≃ Fin (Finset.univ.image h).card :=
        Fin.castOrderIso List.length_ofFn |>.toEquiv
      have hsum' := sum_iwahoriLevelStep_prefix_local h (l.cast List.length_ofFn)
      rw [Finset.sum_filter]
      refine (Fintype.sum_equiv eL _ (fun l₁ ↦
          if l₁ ≤ l.cast List.length_ofFn then iwahoriLevelStep h l₁ else 0) fun m ↦ ?_).trans
        hsum'
      have hm_iff : eL m ≤ l.cast List.length_ofFn ↔ m ≤ l := Iff.rfl
      by_cases hm : m ≤ l
      · rw [ite_eq_left_iff.mpr fun h1 ↦ absurd hm h1,
          ite_eq_left_iff.mpr fun h1 ↦ absurd (hm_iff.mpr hm) h1]
        rfl
      · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hm,
          ite_eq_right_iff.mpr fun h1 ↦ absurd (hm_iff.mp h1) hm]
    rw [hsum_eq]
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp
      (iwahoriSortedValues_mem_local h (l.cast List.length_ofFn))
    refine ⟨?_, hi₀ ▸ hle1 i₀⟩
    have hne : (L.getD l.val ∅).Nonempty := by
      rw [List.getD_eq_getElem _ _ l.isLt]
      exact ((isSigmaPartition_def σ L).mp hL_part).1 _ (List.getElem_mem l.isLt)
    rw [blockLowerBound_of_nonempty σ hne, neg_le]
    refine Finset.le_inf' hne _ fun i hi ↦ ?_
    rw [List.getD_eq_getElem _ _ l.isLt] at hi
    change i ∈ (List.ofFn fun l ↦ iwahoriLevelPart h l)[l.val] at hi
    rw [List.getElem_ofFn, mem_iwahoriLevelPart_iff] at hi
    have hi' : h i = iwahoriSortedValues h (l.cast List.length_ofFn) := hi
    rw [← hi']
    split_ifs with his
    · linarith [(hle i).2 his]
    · linarith [(hle i).1 (not_lt.mp his)]

/-- Backward membership preservation: `(L, ν)` maps into `HSet σ e`. -/
theorem lnToH_mem {n : ℕ} {σ : Equiv.Perm (Fin n)} (_hσ : σ ∈ involutionSet n)
    {e : Fin n → ℤ} {L : List (Finset (Fin n))} (hL : L ∈ sigmaPartitions n σ)
    {ν : Fin L.length → ℤ} (hν : ν ∈ nuIndexSet σ L L.length e) :
    lnToH L ν ∈ HSet σ e := by
  have hpart := mem_sigmaPartitions_iff.mp hL
  obtain ⟨_, hnu_sum⟩ := mem_nuIndexSet_iff.mp hν
  rw [mem_HSet_iff]
  have hcov (i : Fin n) : ∃ l : Fin L.length, i ∈ L[l] := by
    rw [← mem_foldr_union_iff, ((isSigmaPartition_def σ L).mp hpart).2.2.2]
    exact Finset.mem_univ i
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hcov i
    rw [lnToH_of_mem hpart ν hl]
    exact (hnu_sum l).2
  · obtain ⟨l, hl⟩ := hcov i
    have hstab : σ i ∈ L[l] :=
      ((isSigmaPartition_def σ L).mp hpart).2.2.1 L[l] (List.getElem_mem l.isLt) i hl
    rw [lnToH_of_mem hpart ν hl, lnToH_of_mem hpart ν hstab]
  · obtain ⟨l, hl⟩ := hcov i
    rw [lnToH_of_mem hpart ν hl]
    have hlb := (hnu_sum l).1
    rw [List.getD_eq_getElem _ _ l.isLt] at hlb
    change -blockLowerBound σ L[l] e ≤ _ at hlb
    have hbm := blockLowerBound_le_of_mem σ hl e
    refine ⟨fun hσi ↦ ?_, fun hiσ ↦ ?_⟩
    · rw [ite_eq_right (not_lt.mpr hσi)] at hbm; omega
    · rw [ite_eq_left hiσ] at hbm; omega

/-- Left inverse property `lnToH (hToLN h).1 (hToLN h).2 = h` for `h ∈ HSet σ e`. -/
theorem lnToH_hToLN {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ involutionSet n)
    {e h : Fin n → ℤ} (hh : h ∈ HSet σ e) :
    lnToH (hToLN h).1 (hToLN h).2 = h := by
  have hL := mem_sigmaPartitions_iff.mp (hToLN_mem hσ hh).1
  ext i
  obtain ⟨l, hl⟩ : ∃ l : Fin (hToLN h).1.length, i ∈ (hToLN h).1[l] := by
    rw [← mem_foldr_union_iff, ((isSigmaPartition_def σ (hToLN h).1).mp hL).2.2.2]
    exact Finset.mem_univ i
  rw [lnToH_of_mem hL _ hl]
  let eL : Fin (hToLN h).1.length ≃ Fin (Finset.univ.image h).card :=
    Fin.castOrderIso List.length_ofFn |>.toEquiv
  have hsum' := sum_iwahoriLevelStep_prefix_local h (l.cast List.length_ofFn)
  have heq : ∑ m ∈ Finset.univ.filter (· ≤ l), (hToLN h).2 m =
      iwahoriSortedValues h (l.cast List.length_ofFn) := by
    rw [Finset.sum_filter]
    refine (Fintype.sum_equiv eL _ (fun l₁ ↦
        if l₁ ≤ l.cast List.length_ofFn then iwahoriLevelStep h l₁ else 0) fun m ↦ ?_).trans
      hsum'
    have hm_iff : eL m ≤ l.cast List.length_ofFn ↔ m ≤ l := Iff.rfl
    by_cases hm : m ≤ l
    · rw [ite_eq_left_iff.mpr fun h1 ↦ absurd hm h1,
        ite_eq_left_iff.mpr fun h1 ↦ absurd (hm_iff.mpr hm) h1]
      rfl
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hm,
        ite_eq_right_iff.mpr fun h1 ↦ absurd (hm_iff.mp h1) hm]
  rw [heq]
  change i ∈ (List.ofFn fun l ↦ iwahoriLevelPart h l)[l.val] at hl
  rw [List.getElem_ofFn, mem_iwahoriLevelPart_iff] at hl
  exact hl.symm

/-- Right inverse and level-set agreement for `h = lnToH L ν`. -/
theorem hToLN_props {n : ℕ} {σ : Equiv.Perm (Fin n)} (_hσ : σ ∈ involutionSet n)
    {e : Fin n → ℤ} {L : List (Finset (Fin n))} (hL : L ∈ sigmaPartitions n σ)
    {ν : Fin L.length → ℤ} (hν : ν ∈ nuIndexSet σ L L.length e) :
    let h := lnToH L ν
    let lam : Fin L.length → ℤ := fun l ↦ ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
    ∃ hcard : (Finset.univ.image h).card = L.length,
      (∀ l : Fin L.length, iwahoriSortedValues h (l.cast hcard.symm) = lam l) ∧
      (∀ l : Fin L.length, iwahoriLevelPart h (l.cast hcard.symm) = L[l]) ∧
      hToLN h = ⟨L, ν⟩ := by
  intro h lam
  have hpart := mem_sigmaPartitions_iff.mp hL
  obtain ⟨hnu_pos, _⟩ := mem_nuIndexSet_iff.mp hν
  have hlam_strict : StrictMono lam := by
    intro l₁ l₂ hlt
    have hsub : Finset.univ.filter (· ≤ l₁) ⊆ Finset.univ.filter (· ≤ l₂) := fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.trans hlt.le⟩
    rw [← sub_pos]
    dsimp [lam]
    rw [← Finset.sum_sdiff_eq_sub hsub]
    refine Finset.sum_pos (fun m hm ↦ ?_) ⟨l₂, Finset.mem_sdiff.mpr ?_⟩
    · have hm' := Finset.mem_sdiff.mp hm
      have hm_lt : l₁ < m :=
        not_le.mp (fun hle ↦ hm'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      exact hnu_pos m (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl, not_le, hlt, and_self]
  have himg : Finset.univ.image h = Finset.univ.image lam := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
    · have hcov : i ∈ L.foldr (· ∪ ·) ∅ :=
        ((isSigmaPartition_def σ L).mp hpart).2.2.2 ▸ Finset.mem_univ i
      obtain ⟨l, hl⟩ := (mem_foldr_union_iff L i).mp hcov
      exact ⟨l, (lnToH_of_mem hpart ν hl).symm.trans hi⟩
    · have hne := ((isSigmaPartition_def σ L).mp hpart).1 L[l] (List.getElem_mem l.isLt)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (lnToH_of_mem hpart ν hi).trans hl⟩
  obtain ⟨hcard, hval⟩ := iwahoriSortedValues_eq_of_strictMono lam hlam_strict himg
  have hpart_eq (l : Fin L.length) : iwahoriLevelPart h (l.cast hcard.symm) = L[l] := by
    ext i
    rw [mem_iwahoriLevelPart_iff, hval l]
    refine ⟨fun hi ↦ ?_, fun hi ↦ (lnToH_of_mem hpart ν hi)⟩
    have hcov : i ∈ L.foldr (· ∪ ·) ∅ :=
      ((isSigmaPartition_def σ L).mp hpart).2.2.2 ▸ Finset.mem_univ i
    obtain ⟨l', hl'⟩ := (mem_foldr_union_iff L i).mp hcov
    dsimp only [h] at hi
    rw [lnToH_of_mem hpart ν hl'] at hi
    obtain rfl : l' = l := hlam_strict.injective hi
    exact hl'
  have hL_eq : (hToLN h).1 = L := by
    rw [hToLN_def]
    dsimp only
    apply List.ext_getElem (by simp [hcard])
    intro k hk₁ hk₂
    simp only [List.getElem_ofFn]
    exact hpart_eq ⟨k, hk₂⟩
  have hν_eq : HEq (hToLN h).2 ν := by
    have hlen : (hToLN h).1.length = (Finset.univ.image h).card := by rw [hToLN_def]; simp
    refine heq_fin_fun (congrArg List.length hL_eq) _ _ fun l ↦ ?_
    have hk_lt : l.val < L.length := (congrArg List.length hL_eq) ▸ l.isLt
    have hstep : (hToLN h).2 l = iwahoriLevelStep h (l.cast hlen) := rfl
    rw [hstep, iwahoriLevelStep_def]
    by_cases hl0 : (l.cast hlen).val = 0
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hl0 hne]
      have h0_lt : 0 < L.length := by have : l.val = 0 := hl0; omega
      have h0 : (l.cast (congrArg List.length hL_eq) : Fin L.length) = ⟨0, h0_lt⟩ := Fin.ext hl0
      have h0' : (l.cast hlen : Fin (Finset.univ.image h).card) =
          (⟨0, h0_lt⟩ : Fin L.length).cast hcard.symm := Fin.ext hl0
      rw [h0', hval ⟨0, h0_lt⟩, h0]
      dsimp [lam]
      rw [Finset.sum_eq_single ⟨0, h0_lt⟩]
      · intro b hb hne; exfalso
        have hle : b.val ≤ 0 := (Finset.mem_filter.mp hb).2
        exact hne (Fin.ext (by change b.val = 0; omega))
      · simp [Fin.le_def]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hl0]
      have hl_pos : 1 ≤ l.val := by have hne : l.val ≠ 0 := hl0; omega
      have hk1_lt : l.val - 1 < L.length := by omega
      have h_prev : (⟨(l.cast hlen).val - 1, by
          have := (l.cast hlen).isLt; omega⟩ : Fin (Finset.univ.image h).card) =
          (⟨l.val - 1, hk1_lt⟩ : Fin L.length).cast hcard.symm := rfl
      have h_cur : (l.cast hlen : Fin (Finset.univ.image h).card) =
          (⟨l.val, hk_lt⟩ : Fin L.length).cast hcard.symm := rfl
      rw [h_prev, h_cur, hval ⟨l.val, hk_lt⟩, hval ⟨l.val - 1, hk1_lt⟩]
      have hsub : (Finset.univ.filter (· ≤ (⟨l.val - 1, hk1_lt⟩ : Fin L.length))) ⊆
          (Finset.univ.filter (· ≤ (⟨l.val, hk_lt⟩ : Fin L.length))) := fun m hm ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_def.mpr (by
            have hm_le : m.val ≤ l.val - 1 := (Finset.mem_filter.mp hm).2
            change m.val ≤ l.val; omega)⟩
      dsimp [lam]
      rw [← Finset.sum_sdiff_eq_sub hsub]
      have hsdiff : Finset.univ.filter (· ≤ (⟨l.val, hk_lt⟩ : Fin L.length)) \
          Finset.univ.filter (· ≤ (⟨l.val - 1, hk1_lt⟩ : Fin L.length)) =
          {l.cast (congrArg List.length hL_eq)} := by
        ext m
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        change (m.val ≤ l.val ∧ ¬ m.val ≤ l.val - 1) ↔ m.val = l.val
        omega
      rw [hsdiff, Finset.sum_singleton]
  exact ⟨hcard, hval, hpart_eq, Sigma.ext hL_eq hν_eq⟩

/-- Distributivity of `∑ ε ∈ Fintype.piFinset S, ∏ i, G i (ε i)`. -/
theorem sum_piFinset_prod_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset α) (G : ι → α → ℂ) :
    (∑ ε ∈ Fintype.piFinset S, ∏ i : ι, G i (ε i)) = ∏ i : ι, ∑ x ∈ S i, G i x := by
  have h1 : (∏ i : ι, ∑ x ∈ S i, G i x) = ∏ i : ι, ∑ x : ↥(S i), G i x.1 :=
    Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort (S i) (G i)).symm
  rw [h1, Fintype.prod_sum]
  symm
  refine Finset.sum_bij (fun f _ i ↦ (f i).1)
    (fun f _ ↦ Fintype.mem_piFinset.mpr fun i ↦ (f i).2)
    (fun a _ b _ hab ↦ funext fun i ↦ Subtype.ext (congrFun hab i))
    (fun ε hε ↦ ⟨fun i ↦ ⟨ε i, Fintype.mem_piFinset.mp hε i⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

section EpsAndContrib

variable {F : Type*} [Field F] [ValuativeRel F]

/-- Finite set of diagonal unit tuples $\varepsilon : \mathrm{Fin}\, n \to \mathfrak{o}_F^\times$
with $\varepsilon_i \in \{1, \delta\}$ on fixed points of $\sigma$ and $\varepsilon_i = 1$
elsewhere. -/
noncomputable def EpsSet {n : ℕ} (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n → 𝒪[F]ˣ) := by
  classical
  exact Fintype.piFinset fun i : Fin n ↦ if σ i = i then ({1, δ} : Finset 𝒪[F]ˣ) else {1}

/-- Defining formula for `EpsSet`. -/
theorem EpsSet_def {n : ℕ} (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n)) :
    EpsSet δ σ = by
      classical
      exact Fintype.piFinset fun i : Fin n ↦ if σ i = i then ({1, δ} : Finset 𝒪[F]ˣ) else {1} := by
  rfl

/-- Membership characterization for `EpsSet`. -/
@[simp, grind =]
theorem mem_EpsSet_iff {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {ε : Fin n → 𝒪[F]ˣ} :
    ε ∈ EpsSet δ σ ↔ (∀ i : Fin n, ε i = 1 ∨ ε i = δ) ∧ (∀ i : Fin n, σ i ≠ i → ε i = 1) := by
  classical
  simp only [EpsSet_def, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1δ, hne⟩ i ↦ ?_⟩
  · have hi := h i; split_ifs at hi
    · exact Finset.mem_insert.mp hi |>.imp id Finset.mem_singleton.mp
    · exact Or.inl (Finset.mem_singleton.mp hi)
  · have hii := h i; rw [ite_eq_right hi] at hii; exact Finset.mem_singleton.mp hii
  · split_ifs with hsi
    · rcases h1δ i with h1 | hδ
      · exact h1 ▸ Finset.mem_insert_self _ _
      · exact hδ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Finset.mem_singleton.mpr (hne i hsi)

/-- Rewriting `EpsSet δ σ` as a `Fintype.piFinset` for any `DecidableEq 𝒪[F]ˣ` instance. -/
theorem EpsSet_eq_piFinset [DecidableEq 𝒪[F]ˣ] {n : ℕ} (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n)) :
    EpsSet δ σ =
      Fintype.piFinset fun i : Fin n ↦ if σ i = i then ({1, δ} : Finset 𝒪[F]ˣ) else {1} := by
  ext ε
  rw [mem_EpsSet_iff, Fintype.mem_piFinset]
  refine ⟨fun ⟨h1δ, hne⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩⟩
  · split_ifs with hsi
    · rcases h1δ i with h1 | hδ
      · rw [h1]; simp
      · rw [hδ]; simp
    · exact Finset.mem_singleton.mpr (hne i hsi)
  · have hi := h i; split_ifs at hi
    · exact (Finset.mem_insert.mp hi).imp id Finset.mem_singleton.mp
    · exact Or.inl (Finset.mem_singleton.mp hi)
  · have hi' := h i; rw [ite_eq_right hi] at hi'; exact Finset.mem_singleton.mp hi'

/-- Splitting a sum over `contribZeroFinset δ e` into nested sums over `involutionSet n`,
`HSet σ e`, and `EpsSet δ σ`. -/
theorem sum_contribZeroFinset_eq {n : ℕ} (δ : 𝒪[F]ˣ) (e : Fin n → ℤ)
    (G : Equiv.Perm (Fin n) → (Fin n → ℤ) → (Fin n → 𝒪[F]ˣ) → ℂ) :
    (∑ p ∈ contribZeroFinset δ e, G p.1 p.2.1 p.2.2) =
      ∑ σ ∈ involutionSet n, ∑ h ∈ HSet σ e, ∑ ε ∈ EpsSet δ σ, G σ h ε := by
  classical
  have hsig : (∑ σ ∈ involutionSet n, ∑ h ∈ HSet σ e, ∑ ε ∈ EpsSet δ σ, G σ h ε) =
      ∑ q ∈ (involutionSet n).sigma (fun σ ↦ (HSet σ e).sigma fun _ ↦ EpsSet δ σ),
        G q.1 q.2.1 q.2.2 := by
    simp_rw [Finset.sum_sigma']
  rw [hsig]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1, ⟨p.2.1, p.2.2⟩⟩)
    (fun q _ ↦ (q.1, q.2.1, q.2.2)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro p hp
    rw [mem_contribZeroFinset_iff, isContribOrbitIndex_iff, isIwahoriRepIndex_iff] at hp
    rcases hp with ⟨⟨hσ, hσh, h1δ, hne⟩, hcard, hle⟩
    have hh_le : ∀ i : Fin n, p.2.1 i ≤ -1 := fun i ↦ by
      by_contra hgt
      have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ 0 ≤ p.2.1 j).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      change _ = 0 at hcard; omega
    refine Finset.mem_sigma.mpr ⟨mem_involutionSet_iff.mpr hσ,
      Finset.mem_sigma.mpr ⟨mem_HSet_iff.mpr ⟨hh_le, hσh, hle⟩,
        mem_EpsSet_iff.mpr ⟨h1δ, hne⟩⟩⟩
  · intro ⟨σ, ⟨h, ε⟩⟩ hq
    rw [Finset.mem_sigma, mem_involutionSet_iff, Finset.mem_sigma, mem_HSet_iff, mem_EpsSet_iff]
      at hq
    rcases hq with ⟨hσ, ⟨hle1, hσh, hle⟩, ⟨h1δ, hne⟩⟩
    rw [mem_contribZeroFinset_iff, isContribOrbitIndex_iff, isIwahoriRepIndex_iff]
    refine ⟨⟨hσ, hσh, h1δ, hne⟩, ?_, hle⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; have hi : h i ≤ -1 := hle1 i; change ¬ 0 ≤ h i; omega

end EpsAndContrib

end PartitionBijection

end Papers.arxiv_2302_04429
