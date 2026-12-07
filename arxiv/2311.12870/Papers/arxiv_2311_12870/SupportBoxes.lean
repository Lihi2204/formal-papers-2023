module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.FockSpace
public import Papers.arxiv_2311_12870.RadialIntegrals

/-!
# Sector Operator Linearity, Radial Box Sets, and Bounded-Creation Support Repair

This module establishes the linearity properties of the sector creation and annihilation operators
and domain predicates, the radial box sets $B_{R,3}^n$ and $(B_{R,3} \setminus B_{r,3})^n$, and the
coordinate support bounds on $F_{n+1}$ together with the genuine-carrier counterexample refuting
$F_{m+1} \subseteq B_{R',3}^{m+1}$ ($m \ge 1$) and its permutation-invariant union repair
$D_{m+1} = F_{m+1} \cup B_{R',3}^{m+1}$ (`arXiv:2311.12870v4`).

## Main declarations

* `Papers.«arxiv-2311.12870».aPlusSector_add`, `aPlusSector_smul`, `aMinusSector_add_ae`,
  `aMinusSector_smul`, `inDomainV_zero`, `inDomainV_add`, `inDomainV_smul`, `inDomainU_zero`,
  `inDomainU_smul`, `inDomainU_add`: linearity of the pointwise sector operators, unconditional
  subspace closure of $V$, and fiber-integrability-guarded closure of $U$.
* `Papers.«arxiv-2311.12870».ballBox`, `annulusBox`, `repairedSetD`,
  `insertCoord_mem_setF_subset_ball3`, `indicator_setF_aPlusSector_eq_zero_of_notMem_ballBox`,
  `indicator_repairedSetD_aPlusSector_eq_ballBox`, `not_setF_subset_ballBox`: radial box sets,
  coordinate bounds on $F_{n+1}$, repaired bounded-creation set $D_{m+1}$, and counterexample
  refuting $F_{m+1} \subseteq B_{R',3}^{m+1}$.

## Source correspondence

* Section 3, Eq. `\label{V_def}`: `inDomainV_zero`, `inDomainV_add`, `inDomainV_smul`,
  `inDomainU_zero`, `inDomainU_smul`, `inDomainU_add`.
* Section 6, lines 1436–1450 and Section 8, line 2456: `ballBox`, `annulusBox`, `repairedSetD`,
  `insertCoord_mem_setF_subset_ball3`, `indicator_setF_aPlusSector_eq_zero_of_notMem_ballBox`,
  `indicator_repairedSetD_aPlusSector_eq_ballBox`, `not_setF_subset_ballBox`.

## Formalization notes

* Section 6, line 1447 and Section 8, line 2456 (`arXiv:2311.12870v4`): the text asserts that for
  a fixed $m \ge 1$ there exists $R'$ such that $F_{m+1} \subseteq B_{R',3}^{m+1}$. Because
  $(F_m^\complement \times \mathbb{R}^3) \cap E_{m+1} \subseteq F_{m+1}$ contains configurations
  whose first $m$ photon momenta have arbitrarily large common norm $R'$ (forcing them outside
  $F_m$) and whose last photon momentum lies in $E_{m+1}$ with norm $> \exp(p_{m+1}/2) > R'$, the
  set $F_{m+1}$ is unbounded for every $m \ge 1$ (`not_setF_subset_ballBox`). What holds is that
  $\mathrm{supp}(1_{F_{m+1} \times \mathbb{R}^3} \hat A^+_m g) \subseteq B_{R_0,3}^{m+1} \times
  \mathbb{R}^3$ whenever $g$ has photon momenta bounded by $R$, so taking the union
  $D_{m+1} = F_{m+1} \cup B_{R',3}^{m+1}$ ($R' \ge R_0$) satisfies $F_{m+1} \subseteq D_{m+1}$,
  $\mathcal{S} D_{m+1} = D_{m+1}$, and $1_{D_{m+1} \times \mathbb{R}^3} \hat A^+_m g =
  1_{B_{R',3}^{m+1} \times \mathbb{R}^3} \hat A^+_m g$.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2311_12870

/-! ### 1. Linearity of Sector Operators and Domain Subspace Closure -/

/-- The creation summand $\hat A^+_{n,i}$ maps $0$ to $0$. -/
@[simp]
theorem aPlusTerm_zero (n : ℕ) (i : Fin (n + 1)) :
    aPlusTerm n i (0 : ConfigSpace n → ℂ) = 0 := by
  ext x
  simp [aPlusTerm_apply]

/-- Pointwise additivity of the creation summand $\hat A^+_{n,i}$. -/
theorem aPlusTerm_add (n : ℕ) (i : Fin (n + 1)) (f g : ConfigSpace n → ℂ) :
    aPlusTerm n i (f + g) = aPlusTerm n i f + aPlusTerm n i g := by
  ext x
  simp [aPlusTerm_apply, mul_add]

/-- Pointwise $\mathbb{C}$-homogeneity of the creation summand $\hat A^+_{n,i}$. -/
theorem aPlusTerm_smul (n : ℕ) (i : Fin (n + 1)) (c : ℂ) (f : ConfigSpace n → ℂ) :
    aPlusTerm n i (c • f) = c • aPlusTerm n i f := by
  ext x
  simp only [aPlusTerm_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The sector creation operator $\hat A^+_n$ maps $0$ to $0$. -/
@[simp]
theorem aPlusSector_zero (n : ℕ) : aPlusSector n (0 : ConfigSpace n → ℂ) = 0 := by
  ext x
  simp [aPlusSector_apply]

/-- Unconditional pointwise additivity of the sector creation operator $\hat A^+_n$. -/
theorem aPlusSector_add (n : ℕ) (f g : ConfigSpace n → ℂ) :
    aPlusSector n (f + g) = aPlusSector n f + aPlusSector n g := by
  ext x
  simp [aPlusSector_apply, aPlusTerm_add, Finset.sum_add_distrib]

/-- Unconditional pointwise $\mathbb{C}$-homogeneity of the sector creation operator
$\hat A^+_n$. -/
theorem aPlusSector_smul (n : ℕ) (c : ℂ) (f : ConfigSpace n → ℂ) :
    aPlusSector n (c • f) = c • aPlusSector n f := by
  ext x
  simp [aPlusSector_apply, aPlusTerm_smul, Finset.mul_sum]

/-- The annihilation summand $\hat A^-_{n+1,i}$ maps $0$ to $0$. -/
@[simp]
theorem aMinusTerm_zero (n : ℕ) (i : Fin (n + 1)) :
    aMinusTerm n i (0 : ConfigSpace (n + 1) → ℂ) = 0 := by
  ext x
  simp [aMinusTerm_apply]

/-- Unconditional pointwise $\mathbb{C}$-homogeneity of the annihilation summand
$\hat A^-_{n+1,i}$. -/
theorem aMinusTerm_smul (n : ℕ) (i : Fin (n + 1)) (c : ℂ) (f : ConfigSpace (n + 1) → ℂ) :
    aMinusTerm n i (c • f) = c • aMinusTerm n i f := by
  ext x
  rw [aMinusTerm_apply, Pi.smul_apply, aMinusTerm_apply, smul_eq_mul]
  have hfun :
      (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * (c • f) (insertCoord i q x.1, x.2 - q)) =
      fun q : Vec3 ↦
        c * ((((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i q x.1, x.2 - q)) := by
    ext q
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, integral_const_mul]
  ring

/-- The sector annihilation operator $\hat A^-_{n+1}$ maps $0$ to $0$. -/
@[simp]
theorem aMinusSector_zero (n : ℕ) : aMinusSector n (0 : ConfigSpace (n + 1) → ℂ) = 0 := by
  ext x
  simp [aMinusSector_apply]

/-- Unconditional pointwise $\mathbb{C}$-homogeneity of the sector annihilation operator
$\hat A^-_{n+1}$. -/
theorem aMinusSector_smul (n : ℕ) (c : ℂ) (f : ConfigSpace (n + 1) → ℂ) :
    aMinusSector n (c • f) = c • aMinusSector n f := by
  ext x
  simp [aMinusSector_apply, aMinusTerm_smul, Finset.mul_sum]

/-- Almost-everywhere $\mathbb{C}$-homogeneity of the sector annihilation operator
$\hat A^-_{n+1}$. -/
theorem aMinusSector_smul_ae (n : ℕ) (c : ℂ) (f : ConfigSpace (n + 1) → ℂ) :
    aMinusSector n (c • f) =ᵐ[volume] c • aMinusSector n f :=
  Eventually.of_forall (congrFun (aMinusSector_smul n c f))

/-- Conditional almost-everywhere additivity of $\hat A^-_{n+1,i}$ under fiber integrability. -/
theorem aMinusTerm_add_ae {n : ℕ} (i : Fin (n + 1)) {f g : ConfigSpace (n + 1) → ℂ}
    (hf : ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i q x.1, x.2 - q)) volume)
    (hg : ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g (insertCoord i q x.1, x.2 - q)) volume) :
    aMinusTerm n i (f + g) =ᵐ[volume] aMinusTerm n i f + aMinusTerm n i g := by
  filter_upwards [hf, hg] with x hfx hgx
  rw [Pi.add_apply, aMinusTerm_apply, aMinusTerm_apply, aMinusTerm_apply]
  have hfun :
      (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * (f + g) (insertCoord i q x.1, x.2 - q)) =
      fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i q x.1, x.2 - q) +
          (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g (insertCoord i q x.1, x.2 - q) := by
    ext q
    simp [mul_add]
  rw [hfun, integral_add hfx hgx, mul_add]

/-- Conditional almost-everywhere additivity of $\hat A^-_{n+1}$ when the annihilation fiber
integrals of `f` and `g` exist almost everywhere for every coordinate index `i`. -/
theorem aMinusSector_add_ae {n : ℕ} {f g : ConfigSpace (n + 1) → ℂ}
    (hf : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i q x.1, x.2 - q)) volume)
    (hg : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g (insertCoord i q x.1, x.2 - q)) volume) :
    aMinusSector n (f + g) =ᵐ[volume] aMinusSector n f + aMinusSector n g := by
  filter_upwards [eventually_all.mpr fun i ↦ aMinusTerm_add_ae i (hf i) (hg i)] with x hx
  simp [aMinusSector_apply, hx, Finset.sum_add_distrib]

/-- Pointwise additivity of `indicatorT`. -/
theorem indicatorT_add (n : ℕ) (f g : ConfigSpace n → ℂ) :
    indicatorT n (f + g) = indicatorT n f + indicatorT n g := by
  ext x
  by_cases hx : x ∈ setF n ×ˢ (Set.univ : Set Vec3) <;> simp [indicatorT_def, hx]

/-- Pointwise $\mathbb{C}$-homogeneity of `indicatorT`. -/
theorem indicatorT_smul (n : ℕ) (c : ℂ) (f : ConfigSpace n → ℂ) :
    indicatorT n (c • f) = c • indicatorT n f := by
  ext x
  by_cases hx : x ∈ setF n ×ˢ (Set.univ : Set Vec3) <;> simp [indicatorT_def, hx]

/-- Pointwise additivity of `indicatorTCompl`. -/
theorem indicatorTCompl_add (n : ℕ) (f g : ConfigSpace n → ℂ) :
    indicatorTCompl n (f + g) = indicatorTCompl n f + indicatorTCompl n g := by
  ext x
  by_cases hx : x ∈ (setF n)ᶜ ×ˢ (Set.univ : Set Vec3) <;> simp [indicatorTCompl_def, hx]

/-- Pointwise $\mathbb{C}$-homogeneity of `indicatorTCompl`. -/
theorem indicatorTCompl_smul (n : ℕ) (c : ℂ) (f : ConfigSpace n → ℂ) :
    indicatorTCompl n (c • f) = c • indicatorTCompl n f := by
  ext x
  by_cases hx : x ∈ (setF n)ᶜ ×ˢ (Set.univ : Set Vec3) <;> simp [indicatorTCompl_def, hx]

private theorem indicatorT_congr_ae {n : ℕ} {f g : ConfigSpace n → ℂ} (hfg : f =ᵐ[volume] g) :
    indicatorT n f =ᵐ[volume] indicatorT n g := by
  rw [indicatorT_def, indicatorT_def]
  exact hfg.indicator

private theorem summable_toReal_eLpNorm_sq_of_add
    {d : ℕ → ℕ} {u v w : ∀ n : ℕ, ConfigSpace (d n) → ℂ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : ∀ n, MemLp (v n) 2 volume)
    (hw_ae : ∀ n, w n =ᵐ[volume] u n + v n)
    (hu_sum : Summable (fun n : ℕ ↦ (eLpNorm (u n) 2 volume).toReal ^ 2))
    (hv_sum : Summable (fun n : ℕ ↦ (eLpNorm (v n) 2 volume).toReal ^ 2)) :
    Summable (fun n : ℕ ↦ (eLpNorm (w n) 2 volume).toReal ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((hu_sum.mul_left 2).add (hv_sum.mul_left 2))
  let U : SectorHilbert (d n) := (hu n).toLp (u n)
  let V : SectorHilbert (d n) := (hv n).toLp (v n)
  have hU : (eLpNorm (u n) 2 volume).toReal = ‖U‖ := (Lp.norm_toLp (u n) (hu n)).symm
  have hV : (eLpNorm (v n) 2 volume).toReal = ‖V‖ := (Lp.norm_toLp (v n) (hv n)).symm
  have hw_lp : MemLp (w n) 2 volume := ((hu n).add (hv n)).ae_eq (hw_ae n).symm
  have hW_eq : hw_lp.toLp (w n) = U + V := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hw_lp, Lp.coeFn_add U V,
      MemLp.coeFn_toLp (hu n), MemLp.coeFn_toLp (hv n), hw_ae n] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  have hW : (eLpNorm (w n) 2 volume).toReal ≤ ‖U‖ + ‖V‖ := by
    rw [← Lp.norm_toLp (w n) hw_lp, hW_eq]
    exact norm_add_le U V
  rw [hU, hV]
  have hnonneg : 0 ≤ (eLpNorm (w n) 2 volume).toReal := ENNReal.toReal_nonneg
  nlinarith [sq_nonneg (‖U‖ - ‖V‖)]

private theorem summable_toReal_eLpNorm_sq_of_smul
    {d : ℕ → ℕ} (c : ℂ) {u w : ∀ n : ℕ, ConfigSpace (d n) → ℂ}
    (hu : ∀ n, MemLp (u n) 2 volume)
    (hw_ae : ∀ n, w n =ᵐ[volume] c • u n)
    (hu_sum : Summable (fun n : ℕ ↦ (eLpNorm (u n) 2 volume).toReal ^ 2)) :
    Summable (fun n : ℕ ↦ (eLpNorm (w n) 2 volume).toReal ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    (hu_sum.mul_left (‖c‖ ^ 2))
  let U : SectorHilbert (d n) := (hu n).toLp (u n)
  have hU : (eLpNorm (u n) 2 volume).toReal = ‖U‖ := (Lp.norm_toLp (u n) (hu n)).symm
  have hw_lp : MemLp (w n) 2 volume := ((hu n).const_smul c).ae_eq (hw_ae n).symm
  have hW_eq : hw_lp.toLp (w n) = c • U := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hw_lp, Lp.coeFn_smul c U,
      MemLp.coeFn_toLp (hu n), hw_ae n] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  rw [← Lp.norm_toLp (w n) hw_lp, hW_eq, norm_smul, hU, mul_pow]

/-- The zero Fock state lies in $V$. -/
@[simp]
theorem inDomainV_zero : inDomainV 0 := by
  rw [inDomainV_iff]
  have hae : ∀ n : ℕ, vSectorFn 0 n =ᵐ[volume] 0 := fun n ↦ by
    rw [vSectorFn_eq_indicatorT_aPlusSector]
    have h0 : ((0 : FockHilbert) n : ConfigSpace n → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 volume
    refine (indicatorT_congr_ae (aPlusSector_congr_ae h0)).trans ?_
    simp [aPlusSector_zero]
  refine ⟨fun n ↦ MemLp.zero.ae_eq (hae n).symm, ?_⟩
  have hsum_eq : (fun n : ℕ ↦ (eLpNorm (vSectorFn 0 n) 2 volume).toReal ^ 2) = fun _ ↦ 0 := by
    ext n
    rw [eLpNorm_congr_ae (hae n), eLpNorm_zero]
    simp
  rw [hsum_eq]
  exact summable_zero

/-- The subset $V \subseteq \mathbf{H}$ is closed under vector addition. -/
theorem inDomainV_add {ψ φ : FockHilbert} (hψ : inDomainV ψ) (hφ : inDomainV φ) :
    inDomainV (ψ + φ) := by
  rw [inDomainV_iff] at hψ hφ ⊢
  have hae : ∀ n : ℕ, vSectorFn (ψ + φ) n =ᵐ[volume] vSectorFn ψ n + vSectorFn φ n := fun n ↦ by
    rw [vSectorFn_eq_indicatorT_aPlusSector, vSectorFn_eq_indicatorT_aPlusSector,
      vSectorFn_eq_indicatorT_aPlusSector]
    have hadd : (((ψ + φ) n : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
        (ψ n : ConfigSpace n → ℂ) + (φ n : ConfigSpace n → ℂ) :=
      Lp.coeFn_add (ψ n) (φ n)
    refine (indicatorT_congr_ae (aPlusSector_congr_ae hadd)).trans ?_
    rw [aPlusSector_add, indicatorT_add]
  exact ⟨fun n ↦ ((hψ.1 n).add (hφ.1 n)).ae_eq (hae n).symm,
    summable_toReal_eLpNorm_sq_of_add hψ.1 hφ.1 hae hψ.2 hφ.2⟩

/-- The subset $V \subseteq \mathbf{H}$ is closed under $\mathbb{C}$-scalar multiplication. -/
theorem inDomainV_smul (c : ℂ) {ψ : FockHilbert} (hψ : inDomainV ψ) :
    inDomainV (c • ψ) := by
  rw [inDomainV_iff] at hψ ⊢
  have hae : ∀ n : ℕ, vSectorFn (c • ψ) n =ᵐ[volume] c • vSectorFn ψ n := fun n ↦ by
    rw [vSectorFn_eq_indicatorT_aPlusSector, vSectorFn_eq_indicatorT_aPlusSector]
    have hsmul : (((c • ψ) n : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
        c • (ψ n : ConfigSpace n → ℂ) :=
      Lp.coeFn_smul c (ψ n)
    refine (indicatorT_congr_ae (aPlusSector_congr_ae hsmul)).trans ?_
    rw [aPlusSector_smul, indicatorT_smul]
  exact ⟨fun n ↦ ((hψ.1 n).const_smul c).ae_eq (hae n).symm,
    summable_toReal_eLpNorm_sq_of_smul c hψ.1 hae hψ.2⟩

/-- The zero Fock state lies in $U$. -/
@[simp]
theorem inDomainU_zero : inDomainU 0 := by
  rw [inDomainU_iff]
  have hae : ∀ n : ℕ, aOpFockFn 0 n =ᵐ[volume] 0 := by
    intro n
    have hsec : ∀ k : ℕ, ((0 : FockHilbert) k : ConfigSpace k → ℂ) =ᵐ[volume] 0 :=
      fun k ↦ Lp.coeFn_zero ℂ 2 volume
    rw [aOpFockFn_def]
    refine (aOpSector_congr_ae hsec n).trans ?_
    cases n with
    | zero => simp [aMinusSector_zero]
    | succ m =>
      refine Eventually.of_forall fun x ↦ ?_
      simp [aPlusSector_zero, aMinusSector_zero]
  refine ⟨fun n ↦ MemLp.zero.ae_eq (hae n).symm, ?_⟩
  have hsum_eq : (fun n : ℕ ↦ (eLpNorm (aOpFockFn 0 n) 2 volume).toReal ^ 2) = fun _ ↦ 0 := by
    ext n
    rw [eLpNorm_congr_ae (hae n), eLpNorm_zero]
    simp
  rw [hsum_eq]
  exact summable_zero

/-- The subset $U \subseteq \mathbf{H}$ is unconditionally closed under $\mathbb{C}$-scalar
multiplication. -/
theorem inDomainU_smul (c : ℂ) {ψ : FockHilbert} (hψ : inDomainU ψ) :
    inDomainU (c • ψ) := by
  rw [inDomainU_iff] at hψ ⊢
  have hae : ∀ n : ℕ, aOpFockFn (c • ψ) n =ᵐ[volume] c • aOpFockFn ψ n := by
    intro n
    have hsec : ∀ k : ℕ, (((c • ψ) k : SectorHilbert k) : ConfigSpace k → ℂ) =ᵐ[volume]
        c • (ψ k : ConfigSpace k → ℂ) :=
      fun k ↦ Lp.coeFn_smul c (ψ k)
    rw [aOpFockFn_def, aOpFockFn_def]
    refine (aOpSector_congr_ae hsec n).trans ?_
    cases n with
    | zero =>
      rw [aOpSector_zero, aOpSector_zero, aMinusSector_smul]
    | succ m =>
      refine Eventually.of_forall fun x ↦ ?_
      simp only [aOpSector_succ, aPlusSector_smul, aMinusSector_smul, Pi.smul_apply, smul_eq_mul]
      ring
  exact ⟨fun n ↦ ((hψ.1 n).const_smul c).ae_eq (hae n).symm,
    summable_toReal_eLpNorm_sq_of_smul c hψ.1 hae hψ.2⟩

/-- Conditional additivity of `aOpFockFn` under sectorwise annihilation fiber integrability. -/
theorem aOpFockFn_add_ae {ψ φ : FockHilbert}
    (hψ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (hφ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * φ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (n : ℕ) :
    aOpFockFn (ψ + φ) n =ᵐ[volume] aOpFockFn ψ n + aOpFockFn φ n := by
  have hsec : ∀ k : ℕ, (((ψ + φ) k : SectorHilbert k) : ConfigSpace k → ℂ) =ᵐ[volume]
      (ψ k : ConfigSpace k → ℂ) + (φ k : ConfigSpace k → ℂ) :=
    fun k ↦ Lp.coeFn_add (ψ k) (φ k)
  rw [aOpFockFn_def, aOpFockFn_def, aOpFockFn_def]
  refine (aOpSector_congr_ae hsec n).trans ?_
  cases n with
  | zero =>
    rw [aOpSector_zero, aOpSector_zero, aOpSector_zero]
    exact aMinusSector_add_ae (hψ_int 0) (hφ_int 0)
  | succ m =>
    filter_upwards [aMinusSector_add_ae (hψ_int (m + 1)) (hφ_int (m + 1))] with x hx
    simp only [aOpSector_succ, Pi.add_apply, aPlusSector_add, hx]
    ring

/-- Conditional closure of $U \subseteq \mathbf{H}$ under vector addition given annihilation fiber
integrability. -/
theorem inDomainU_add {ψ φ : FockHilbert}
    (hψ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (hφ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * φ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (hψ : inDomainU ψ) (hφ : inDomainU φ) :
    inDomainU (ψ + φ) := by
  rw [inDomainU_iff] at hψ hφ ⊢
  have hae := aOpFockFn_add_ae hψ_int hφ_int
  exact ⟨fun n ↦ ((hψ.1 n).add (hφ.1 n)).ae_eq (hae n).symm,
    summable_toReal_eLpNorm_sq_of_add hψ.1 hφ.1 hae hψ.2 hφ.2⟩

/-! ### 2. Radial Box Sets, Coordinate Bounds on $F_{n+1}$, and the Repaired Set $D_{m+1}$ -/

/-- The $n$-fold open origin-centered ball $B_{R,3}^n \subseteq (\mathbb{R}^3)^n$. -/
def ballBox (n : ℕ) (R : ℝ) : Set (PhotonMomenta n) :=
  {k | ∀ j : Fin n, k j ∈ ball3 R}

/-- The $n$-fold half-open spherical annulus $(B_{R,3} \setminus B_{r,3})^n \subseteq
(\mathbb{R}^3)^n$. -/
def annulusBox (n : ℕ) (r R : ℝ) : Set (PhotonMomenta n) :=
  {k | ∀ j : Fin n, k j ∈ annulus3 r R}

theorem ballBox_def (n : ℕ) (R : ℝ) :
    ballBox n R = {k : PhotonMomenta n | ∀ j : Fin n, k j ∈ ball3 R} := by
  rfl

theorem annulusBox_def (n : ℕ) (r R : ℝ) :
    annulusBox n r R = {k : PhotonMomenta n | ∀ j : Fin n, k j ∈ annulus3 r R} := by
  rfl

@[simp, grind =]
theorem mem_ballBox_iff (n : ℕ) (R : ℝ) (k : PhotonMomenta n) :
    k ∈ ballBox n R ↔ ∀ j : Fin n, ‖k j‖ < R := by
  simp [ballBox_def]

@[simp, grind =]
theorem mem_annulusBox_iff (n : ℕ) (r R : ℝ) (k : PhotonMomenta n) :
    k ∈ annulusBox n r R ↔ ∀ j : Fin n, ‖k j‖ < R ∧ r ≤ ‖k j‖ := by
  simp [annulusBox_def]

/-- `ballBox n R` is measurable. -/
theorem measurableSet_ballBox (n : ℕ) (R : ℝ) : MeasurableSet (ballBox n R) := by
  have heq : ballBox n R = ⋂ j : Fin n, (fun k : PhotonMomenta n ↦ k j) ⁻¹' ball3 R := by
    ext k; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_ball3 R)

/-- `annulusBox n r R` is measurable. -/
theorem measurableSet_annulusBox (n : ℕ) (r R : ℝ) : MeasurableSet (annulusBox n r R) := by
  have heq : annulusBox n r R = ⋂ j : Fin n, (fun k : PhotonMomenta n ↦ k j) ⁻¹' annulus3 r R := by
    ext k; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_annulus3 r R)

/-- Every annulus box is contained in the outer ball box, with equality when `r ≤ 0`. -/
theorem annulusBox_subset_ballBox (n : ℕ) (r R : ℝ) :
    annulusBox n r R ⊆ ballBox n R :=
  fun _ hk ↦ mem_ballBox_iff _ _ _ |>.mpr fun j ↦ ((mem_annulusBox_iff _ _ _ _).mp hk j).1

/-- When `r ≤ 0`, `annulusBox n r R` coincides with `ballBox n R`. -/
theorem annulusBox_eq_ballBox_of_nonpos (n : ℕ) {r : ℝ} (hr : r ≤ 0) (R : ℝ) :
    annulusBox n r R = ballBox n R := by
  ext k
  simp only [mem_annulusBox_iff, mem_ballBox_iff]
  exact ⟨fun h j ↦ (h j).1, fun h j ↦ ⟨h j, hr.trans (norm_nonneg (k j))⟩⟩

/-- Monotonicity of `annulusBox n r R` under widening the radial shell `[r, R)`. -/
theorem annulusBox_mono {n : ℕ} {r r' R R' : ℝ} (hr : r' ≤ r) (hR : R ≤ R') :
    annulusBox n r R ⊆ annulusBox n r' R' := by
  intro k hk
  rw [mem_annulusBox_iff] at hk ⊢
  exact fun j ↦ ⟨(hk j).1.trans_le hR, hr.trans (hk j).2⟩

/-- `ballBox n R` is invariant under coordinate permutations. -/
@[simp]
theorem symmetrizeSet_ballBox (n : ℕ) (R : ℝ) :
    symmetrizeSet (ballBox n R) = ballBox n R := by
  ext k
  rw [mem_symmetrizeSet_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hk ↦ ⟨Equiv.refl (Fin n), by simpa using hk⟩⟩
  rw [mem_ballBox_iff] at hσ ⊢
  intro j
  simpa using hσ (σ.symm j)

private theorem symmetrizeSet_union {n : ℕ} (X Y : Set (PhotonMomenta n)) :
    symmetrizeSet (X ∪ Y) = symmetrizeSet X ∪ symmetrizeSet Y := by
  ext k
  simp [mem_symmetrizeSet_iff, exists_or]

private def succAboveSubtypeEquivLocal {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ i} :=
  Equiv.ofBijective
    (fun j : Fin n ↦ ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
      fun ⟨_, hx⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hx; ⟨j, Subtype.ext hj⟩⟩

private theorem exists_perm_init_permCoord {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ e : Equiv.Perm (Fin n), ∀ k : PhotonMomenta (n + 1),
      Fin.init (permCoord σ k) = permCoord e (removeCoord (σ (Fin.last n)) k) := by
  let r := σ (Fin.last n)
  let σSub : {x : Fin (n + 1) // x ≠ Fin.last n} ≃ {y : Fin (n + 1) // y ≠ r} :=
    { toFun := fun x ↦ ⟨σ x.1, σ.injective.ne x.2⟩
      invFun := fun y ↦ ⟨σ.symm y.1, fun h ↦ y.2 (by simp [r, ← h])⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  let e : Equiv.Perm (Fin n) :=
    (succAboveSubtypeEquivLocal (Fin.last n)).trans
      (σSub.trans (succAboveSubtypeEquivLocal r).symm)
  refine ⟨e, fun k ↦ ?_⟩
  rw [← removeCoord_last]
  funext j
  have hj : r.succAbove (e j) = σ ((Fin.last n).succAbove j) := by
    change ((succAboveSubtypeEquivLocal r
      ((succAboveSubtypeEquivLocal r).symm
        (σSub (succAboveSubtypeEquivLocal (Fin.last n) j)))) : Fin (n + 1)) =
      σ ((Fin.last n).succAbove j)
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [removeCoord_apply, permCoord_apply]
  exact congrArg k hj.symm

/-- For fixed $k \in (\mathbb{R}^3)^n$ and insertion index $i \in \mathrm{Fin}\,(n + 1)$, every
inserted photon momentum $q \in \mathbb{R}^3$ satisfying $\mathrm{insertCoord}\, i\, q\, k \in
F_{n+1}$ has norm strictly bounded by $\exp(p_{n+1}(k))$. -/
theorem insertCoord_mem_setF_subset_ball3 (n : ℕ) (k : PhotonMomenta n) (i : Fin (n + 1)) :
    {q : Vec3 | insertCoord i q k ∈ setF (n + 1)} ⊆ ball3 (Real.exp (pWeight n k)) := by
  intro q hq
  simp only [Set.mem_ofPred_eq] at hq
  rw [mem_ball3_iff]
  cases n with
  | zero =>
    rw [setF_one] at hq
    exact False.elim hq
  | succ m =>
    rw [setF_add_two, mem_symmetrizeSet_iff] at hq
    obtain ⟨σ, _, hσE⟩ := hq
    set k' := permCoord σ (insertCoord i q k)
    have hq_le_last : ‖q‖ ≤ ‖k' (Fin.last (m + 1))‖ := by
      have h := norm_le_norm_last_of_mem_shellE hσE (σ.symm i)
      have hk'_i : k' (σ.symm i) = q := by
        simp [k']
      rwa [hk'_i] at h
    by_cases hri : σ (Fin.last (m + 1)) = i
    · obtain ⟨e, he⟩ := exists_perm_init_permCoord σ
      have hinit : Fin.init k' = permCoord e k := by
        rw [he (insertCoord i q k), hri, removeCoord_insertCoord_self]
      have hp : pWeight (m + 1) (Fin.init k') = pWeight (m + 1) k := by
        rw [hinit, pWeight_permCoord]
      exact hq_le_last.trans_lt (hp ▸ (mem_shellE_iff (m + 1) k').mp hσE |>.2)
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hri
      have hlast_eq : k' (Fin.last (m + 1)) = k l := by
        simp [k', ← hl]
      have hkl : ‖k l‖ < Real.exp (pWeight (m + 1) k / 2) :=
        norm_lt_exp_pWeight_div_two (m + 1) k l
      have hhalf : Real.exp (pWeight (m + 1) k / 2) < Real.exp (pWeight (m + 1) k) :=
        Real.exp_lt_exp.mpr (by linarith [pWeight_pos (m + 1) k])
      exact (hq_le_last.trans_eq (congrArg norm hlast_eq)).trans_lt (hkl.trans hhalf)

/-- If $g : \mathrm{ConfigSpace}\, m \to \mathbb{C}$ vanishes whenever some photon momentum has
norm $\ge R$ ($R > 0$), then $1_{F_{m+1} \times \mathbb{R}^3} \hat A^+_m g$ vanishes outside
$B_{R_0, 3}^{m+1} \times \mathbb{R}^3$ where $R_0 = \exp(e^{m+1} (R^2 + 1)^{2m})$. -/
theorem indicator_setF_aPlusSector_eq_zero_of_notMem_ballBox
    {m : ℕ} {R : ℝ} (hR : 0 < R) {g : ConfigSpace m → ℂ}
    (hg : ∀ x : ConfigSpace m, (∃ j : Fin m, R ≤ ‖x.1 j‖) → g x = 0)
    {x : ConfigSpace (m + 1)}
    (hx : x ∉ ballBox (m + 1) (Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m))) ×ˢ
      (Set.univ : Set Vec3)) :
    (setF (m + 1) ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g) x = 0 := by
  by_cases hxF : x ∈ setF (m + 1) ×ˢ (Set.univ : Set Vec3)
  · rw [Set.indicator_of_mem hxF, aPlusSector_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [aPlusTerm_apply]
    by_cases hrem : ∃ j : Fin m, R ≤ ‖removeCoord i x.1 j‖
    · rw [hg (removeCoord i x.1, x.2 + x.1 i) hrem, mul_zero]
    · push Not at hrem
      exfalso
      apply hx
      refine ⟨(mem_ballBox_iff _ _ _).mpr fun j₀ ↦ ?_, trivial⟩
      set k' := removeCoord i x.1
      have hins : insertCoord i (x.1 i) k' ∈ setF (m + 1) := by
        simpa [k'] using hxF.1
      have hxi : ‖x.1 i‖ < Real.exp (pWeight m k') :=
        (mem_ball3_iff _ _).mp (insertCoord_mem_setF_subset_ball3 m k' i hins)
      have hp_le : pWeight m k' ≤ Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m) := by
        rw [pWeight_apply]
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc
          ∏ j : Fin m, (‖k' j‖ ^ 2 + 1) ^ 2 ≤ ∏ _j : Fin m, (R ^ 2 + 1) ^ 2 := by
            gcongr with j _
            exact (hrem j).le
          _ = ((R ^ 2 + 1) ^ 2) ^ m := by simp
          _ = (R ^ 2 + 1) ^ (2 * m) := (pow_mul (R ^ 2 + 1) 2 m).symm
      have hxi_R0 : ‖x.1 i‖ < Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m)) :=
        hxi.trans_le (Real.exp_le_exp.mpr hp_le)
      by_cases hj₀ : j₀ = i
      · exact hj₀ ▸ hxi_R0
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj₀
        have hl_lt : ‖x.1 (i.succAbove l)‖ < R := by
          simpa [k', removeCoord_apply] using hrem l
        have hR_le_pow : R ≤ (R ^ 2 + 1) ^ (2 * m) := by
          have h1 : (1 : ℝ) ≤ R ^ 2 + 1 := by linarith [sq_nonneg R]
          have hR_le : R ≤ R ^ 2 + 1 := by nlinarith [sq_nonneg (R - 1)]
          have hm_ne : 2 * m ≠ 0 := by
            have := l.pos
            omega
          exact hR_le.trans (le_self_pow₀ h1 hm_ne)
        have hexp1 : (1 : ℝ) ≤ Real.exp (m + 1 : ℝ) :=
          Real.one_le_exp (by positivity)
        have harg : R ≤ Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m) :=
          hR_le_pow.trans (le_mul_of_one_le_left (by positivity) hexp1)
        have hexp_lt : Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m) <
            Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m)) := by
          linarith [Real.add_one_le_exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m))]
        exact hl_lt.trans (harg.trans_lt hexp_lt)
  · exact Set.indicator_of_notMem hxF _

/-- The repaired bounded-creation photon set $D_{m+1}(R') = F_{m+1} \cup B_{R',3}^{m+1}$. -/
def repairedSetD (m : ℕ) (R' : ℝ) : Set (PhotonMomenta (m + 1)) :=
  setF (m + 1) ∪ ballBox (m + 1) R'

theorem repairedSetD_def (m : ℕ) (R' : ℝ) :
    repairedSetD m R' = setF (m + 1) ∪ ballBox (m + 1) R' := by
  rfl

/-- `repairedSetD m R'` is measurable. -/
theorem measurableSet_repairedSetD (m : ℕ) (R' : ℝ) :
    MeasurableSet (repairedSetD m R') :=
  (MeasurableSet.setF (m + 1)).union (measurableSet_ballBox (m + 1) R')

/-- `setF (m + 1)` is contained in `repairedSetD m R'`. -/
theorem setF_subset_repairedSetD (m : ℕ) (R' : ℝ) :
    setF (m + 1) ⊆ repairedSetD m R' :=
  Set.subset_union_left

/-- `repairedSetD m R'` is invariant under coordinate permutations. -/
@[simp]
theorem symmetrizeSet_repairedSetD (m : ℕ) (R' : ℝ) :
    symmetrizeSet (repairedSetD m R') = repairedSetD m R' := by
  rw [repairedSetD_def, symmetrizeSet_union, symmetrizeSet_setF, symmetrizeSet_ballBox]

/-- When $g : \mathrm{ConfigSpace}\, m \to \mathbb{C}$ vanishes whenever some photon momentum has
norm $\ge R$ ($R > 0$) and $R' \ge \exp(e^{m+1}(R^2 + 1)^{2m})$, truncating $\hat A^+_m g$ to
$(F_{m+1} \cup B_{R',3}^{m+1}) \times \mathbb{R}^3$ coincides identically with truncating to
$B_{R',3}^{m+1} \times \mathbb{R}^3$. -/
theorem indicator_repairedSetD_aPlusSector_eq_ballBox
    {m : ℕ} {R R' : ℝ} (hR : 0 < R)
    (hR' : Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m)) ≤ R')
    {g : ConfigSpace m → ℂ}
    (hg : ∀ x : ConfigSpace m, (∃ j : Fin m, R ≤ ‖x.1 j‖) → g x = 0) :
    ((setF (m + 1) ∪ ballBox (m + 1) R') ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusSector m g) =
      (ballBox (m + 1) R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g) := by
  ext x
  by_cases hxB : x.1 ∈ ballBox (m + 1) R'
  · have hx1 : x ∈ (setF (m + 1) ∪ ballBox (m + 1) R') ×ˢ (Set.univ : Set Vec3) :=
      ⟨Or.inr hxB, trivial⟩
    have hx2 : x ∈ ballBox (m + 1) R' ×ˢ (Set.univ : Set Vec3) := ⟨hxB, trivial⟩
    rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
  · have hx2 : x ∉ ballBox (m + 1) R' ×ˢ (Set.univ : Set Vec3) := fun h ↦ hxB h.1
    rw [Set.indicator_of_notMem hx2]
    by_cases hxF : x.1 ∈ setF (m + 1)
    · have hx1 : x ∈ (setF (m + 1) ∪ ballBox (m + 1) R') ×ˢ (Set.univ : Set Vec3) :=
        ⟨Or.inl hxF, trivial⟩
      have hxF_prod : x ∈ setF (m + 1) ×ˢ (Set.univ : Set Vec3) := ⟨hxF, trivial⟩
      have hxR0 : x ∉
          ballBox (m + 1) (Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m))) ×ˢ
            (Set.univ : Set Vec3) := by
        intro h
        apply hxB
        rw [mem_ballBox_iff]
        exact fun j ↦ ((mem_ballBox_iff _ _ _).mp h.1 j).trans_le hR'
      rw [Set.indicator_of_mem hx1, ← Set.indicator_of_mem hxF_prod (aPlusSector m g)]
      exact indicator_setF_aPlusSector_eq_zero_of_notMem_ballBox hR hg hxR0
    · have hx1 : x ∉ (setF (m + 1) ∪ ballBox (m + 1) R') ×ˢ (Set.univ : Set Vec3) := by
        rintro ⟨hF | hB, _⟩
        · exact hxF hF
        · exact hxB hB
      exact Set.indicator_of_notMem hx1 _

private theorem const_photonMomenta_notMem_setF (n : ℕ) (v : Vec3) :
    (fun _ : Fin n ↦ v) ∉ setF n := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ l =>
      rw [setF_add_two, mem_symmetrizeSet_iff]
      rintro ⟨σ, _, hE⟩
      have hlt := norm_castSucc_lt_norm_last_of_mem_shellE hE (0 : Fin (l + 1))
      simp [permCoord_apply] at hlt

/-- **Counterexample to boundedness of $F_{m+1}$**: for every $m \ge 1$ and every radius $R' > 0$,
the support set $F_{m+1}$ is not contained in the ball box $B_{R',3}^{m+1}$. -/
theorem not_setF_subset_ballBox {m : ℕ} (hm : 1 ≤ m) {R' : ℝ} (hR' : 0 < R') :
    ¬ (setF (m + 1) ⊆ {k : PhotonMomenta (m + 1) | ∀ j, k j ∈ ball3 R'}) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  intro hsub
  let u₀ : Vec3 := EuclideanSpace.single 0 1
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, PiLp.norm_single]
  let k₀ : PhotonMomenta (n + 1) := fun _ ↦ R' • u₀
  have hk₀_norm : ∀ j : Fin (n + 1), ‖k₀ j‖ = R' := fun _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg hR'.le, hu₀_norm, mul_one]
  let p := pWeight (n + 1) k₀
  have hp_pos : 0 < p := pWeight_pos (n + 1) k₀
  have ha_lt_b : Real.exp (p / 2) < Real.exp p :=
    Real.exp_lt_exp.mpr (by linarith)
  let rLast : ℝ := (Real.exp (p / 2) + Real.exp p) / 2
  have hrLast_pos : 0 < rLast := by positivity
  let k : PhotonMomenta (n + 2) := insertCoord (Fin.last (n + 1)) (rLast • u₀) k₀
  have hinit_k : Fin.init k = k₀ := by
    rw [← removeCoord_last, removeCoord_insertCoord_self]
  have hlast_k : k (Fin.last (n + 1)) = rLast • u₀ := by
    simp [k]
  have hlast_norm : ‖k (Fin.last (n + 1))‖ = rLast := by
    rw [hlast_k, norm_smul, Real.norm_of_nonneg hrLast_pos.le, hu₀_norm, mul_one]
  have hk_shell : k ∈ shellE (n + 1) := by
    rw [mem_shellE_iff, hinit_k, hlast_norm]
    exact ⟨by dsimp [rLast, p]; linarith, by dsimp [rLast, p]; linarith⟩
  have hk_memF : k ∈ setF (n + 2) := by
    rw [setF_add_two]
    refine self_subset_symmetrizeSet _ ⟨?_, hk_shell⟩
    rw [mem_extendPhotonSet, mem_compl_iff, hinit_k]
    exact const_photonMomenta_notMem_setF (n + 1) (R' • u₀)
  have hk_ball : ‖k (Fin.last (n + 1))‖ < R' :=
    (mem_ball3_iff _ _).mp (hsub hk_memF (Fin.last (n + 1)))
  have hR'_lt : R' < Real.exp (p / 2) := by
    simpa [hk₀_norm 0, p] using norm_lt_exp_pWeight_div_two (n + 1) k₀ 0
  have hgt : R' < ‖k (Fin.last (n + 1))‖ := by
    rw [hlast_norm]
    dsimp [rLast]
    linarith
  exact hk_ball.not_gt hgt

end Papers.arxiv_2311_12870
end
end
