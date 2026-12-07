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

public import Papers.arxiv_2311_12870.SupportBoxes
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

/-!
# Appendix A: Boson Symmetrization Projection

This module formalizes the Appendix A boson symmetrization projection $\hat{\mathcal{S}}$ on
$\mathbf{H}$, its sectorwise contractivity, idempotence, self-adjointness, commutation with the
creation, annihilation, and $T$-projection operators, invariance of $V$, $U$, and
$\mathrm{Dom}(\hat H_\mathrm{I})$, and the closed symmetric subspace `symFockSubmodule`
from Mads J. Damgaard, *Self-adjointness of a simplified Dirac interaction operator without any
cutoffs* (`arXiv:2311.12870v4`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Appendix A (`\label{app_symmetrize}`), lines 2785–2806: `symmetrizeFn`, `symmetrizeSector`,
  `symmetrizeFock`, `symmetrizeFn_aPlusSector`, `symmetrizeFn_aMinusSector_ae`,
  `symmetrizeFn_indicatorT`, `symmetrizeFn_indicatorTCompl`, `aOpFockFn_symmetrizeFock_ae`,
  `inDomainV_symmetrizeFock`, `inDomainU_symmetrizeFock`, `inDomainH_symmetrizeFock`,
  `symFockSubmodule`, `starProjection_symFockSubmodule_apply`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {Φ : α → β}
    (hmp : MeasurePreserving Φ μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    (∫ x : α, g (Φ x) ∂μ) = ∫ y : β, g y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rwa [hmp.map_eq, eq_comm] at h

private theorem memLp_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hfn : (fun x ↦ ∑ i ∈ Finset.cons a t hat, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_cons, Pi.add_apply]
    exact hfn ▸ (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem lp_coeFn_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} (s : Finset ι) (U : ι → Lp E p μ) :
    ((∑ i ∈ s, U i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, U i x := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | cons a t hat ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (U a) (∑ i ∈ t, U i), ih] with x hadd ht
    rw [hadd, Pi.add_apply, ht, Finset.sum_cons]

private theorem toLp_eq_of_ae {n : ℕ} {f : ConfigSpace n → ℂ} (hf : MemLp f 2 volume)
    {F : SectorHilbert n} (hF : (F : ConfigSpace n → ℂ) =ᵐ[volume] f) : hf.toLp f = F :=
  Lp.ext ((MemLp.coeFn_toLp hf).trans hF.symm)

private theorem toLp_add_of_ae {n : ℕ} {f g h : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hae : h =ᵐ[volume] fun x ↦ f x + g x) : hh.toLp h = hf.toLp f + hg.toLp g := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp hh, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg, hae] with x h0 h1 h2 h3 h4
  rw [h0, h1, Pi.add_apply, h2, h3, h4]

private theorem toLp_smul_of_ae {n : ℕ} (c : ℂ) {f h : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (hae : h =ᵐ[volume] fun x ↦ c • f x) : hh.toLp h = c • hf.toLp f := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp hh, Lp.coeFn_smul c (hf.toLp f),
    MemLp.coeFn_toLp hf, hae] with x h0 h1 h2 h3
  rw [h0, h1, Pi.smul_apply, h2, h3]

/-- Pointwise photon-coordinate symmetrization operator
$(\hat{\mathcal{S}}_n f)(\mathbf{k}_1, \dots, \mathbf{k}_n; \mathbf{p}) =
\frac{1}{n!} \sum_{\sigma \in S_n} f(\mathbf{k}_{\sigma(1)}, \dots, \mathbf{k}_{\sigma(n)};
\mathbf{p})$. -/
def symmetrizeFn (n : ℕ) (f : ConfigSpace n → ℂ) (x : ConfigSpace n) : ℂ :=
  ((Nat.factorial n : ℝ)⁻¹ : ℂ) * ∑ σ : Equiv.Perm (Fin n), f (permCoord σ x.1, x.2)

theorem symmetrizeFn_def (n : ℕ) (f : ConfigSpace n → ℂ) :
    symmetrizeFn n f = fun x ↦ ((Nat.factorial n : ℝ)⁻¹ : ℂ) *
      ∑ σ : Equiv.Perm (Fin n), f (permCoord σ x.1, x.2) := by rfl

@[simp] theorem symmetrizeFn_apply (n : ℕ) (f : ConfigSpace n → ℂ) (x : ConfigSpace n) :
    symmetrizeFn n f x = ((Nat.factorial n : ℝ)⁻¹ : ℂ) *
      ∑ σ : Equiv.Perm (Fin n), f (permCoord σ x.1, x.2) := by rfl

@[simp] theorem symmetrizeFn_zero (n : ℕ) :
    symmetrizeFn n (0 : ConfigSpace n → ℂ) = 0 := by ext x; simp

theorem symmetrizeFn_add (n : ℕ) (f g : ConfigSpace n → ℂ) :
    symmetrizeFn n (f + g) = symmetrizeFn n f + symmetrizeFn n g := by
  ext x; simp [Finset.sum_add_distrib, mul_add]

theorem symmetrizeFn_smul (n : ℕ) (c : ℂ) (f : ConfigSpace n → ℂ) :
    symmetrizeFn n (c • f) = c • symmetrizeFn n f := by
  ext x; simp only [symmetrizeFn_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- `symmetrizeFn n f` is invariant under every coordinate permutation $\tau \in S_n$. -/
theorem symmetrizeFn_permCoord (n : ℕ) (f : ConfigSpace n → ℂ) (τ : Equiv.Perm (Fin n))
    (x : ConfigSpace n) : symmetrizeFn n f (permCoord τ x.1, x.2) = symmetrizeFn n f x := by
  simp only [symmetrizeFn_apply, permCoord_trans]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ σ.trans τ, invFun := fun σ ↦ σ.trans τ.symm
      left_inv := fun σ ↦ by ext j; simp, right_inv := fun σ ↦ by ext j; simp }
  exact congrArg _ (Equiv.sum_comp e fun σ ↦ f (permCoord σ x.1, x.2))

/-- `symmetrizeFn n` is idempotent: $\hat{\mathcal{S}}_n^2 = \hat{\mathcal{S}}_n$. -/
@[simp] theorem symmetrizeFn_idem (n : ℕ) (f : ConfigSpace n → ℂ) :
    symmetrizeFn n (symmetrizeFn n f) = symmetrizeFn n f := by
  ext x; rw [symmetrizeFn_apply]
  simp only [symmetrizeFn_permCoord, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hpos : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private theorem measurePreserving_permCoord_config {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : ConfigSpace n ↦ (permCoord σ x.1, x.2)) volume volume :=
  (measurePreserving_permCoord σ).prod (MeasurePreserving.id volume)

private theorem symmetrizeFn_congr_ae {n : ℕ} {f g : ConfigSpace n → ℂ} (hfg : f =ᵐ[volume] g) :
    symmetrizeFn n f =ᵐ[volume] symmetrizeFn n g := by
  filter_upwards [eventually_all.mpr fun σ : Equiv.Perm (Fin n) ↦
    (measurePreserving_permCoord_config σ).quasiMeasurePreserving.ae_eq_comp hfg] with x hx
  dsimp only [Function.comp_apply] at hx; simp only [symmetrizeFn_apply, hx]

private theorem memLp_permCoord_config {n : ℕ} (σ : Equiv.Perm (Fin n)) {f : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (fun x : ConfigSpace n ↦ f (permCoord σ x.1, x.2)) 2 volume ∧
      eLpNorm (fun x : ConfigSpace n ↦ f (permCoord σ x.1, x.2)) 2 volume = eLpNorm f 2 volume :=
  ⟨hf.comp_measurePreserving (measurePreserving_permCoord_config σ),
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_permCoord_config σ)⟩

/-- `symmetrizeFn n` preserves $L^2(\mathrm{ConfigSpace}\, n)$. -/
theorem memLp_symmetrizeFn {n : ℕ} {f : ConfigSpace n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (symmetrizeFn n f) 2 volume := by
  rw [symmetrizeFn_def]
  exact (memLp_finset_sum_aux Finset.univ fun σ _ ↦ (memLp_permCoord_config σ hf).1).const_smul
    (((Nat.factorial n : ℝ)⁻¹ : ℂ))

private theorem toLp_symmetrizeFn_eq_smul_sum {n : ℕ} {f : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) :
    (memLp_symmetrizeFn hf).toLp (symmetrizeFn n f) = (((Nat.factorial n : ℝ)⁻¹ : ℂ)) •
      ∑ σ : Equiv.Perm (Fin n),
        (memLp_permCoord_config σ hf).1.toLp (fun x ↦ f (permCoord σ x.1, x.2)) := by
  let P : Equiv.Perm (Fin n) → SectorHilbert n := fun σ ↦
    (memLp_permCoord_config σ hf).1.toLp (fun x ↦ f (permCoord σ x.1, x.2))
  refine toLp_eq_of_ae _ ?_
  filter_upwards [Lp.coeFn_smul (((Nat.factorial n : ℝ)⁻¹ : ℂ)) (∑ σ, P σ),
    lp_coeFn_finset_sum_aux Finset.univ P,
    eventually_all.mpr fun σ ↦ MemLp.coeFn_toLp (memLp_permCoord_config σ hf).1]
    with x hSmul hSum hPσ
  rw [hSmul, Pi.smul_apply, hSum, smul_eq_mul, symmetrizeFn_apply]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ hPσ σ)

private theorem norm_symmetrizeFn_toLp_le {n : ℕ} {f : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) : ‖(memLp_symmetrizeFn hf).toLp (symmetrizeFn n f)‖ ≤ ‖hf.toLp f‖ := by
  let P : Equiv.Perm (Fin n) → SectorHilbert n := fun σ ↦
    (memLp_permCoord_config σ hf).1.toLp (fun x ↦ f (permCoord σ x.1, x.2))
  have hP_norm : ∀ σ : Equiv.Perm (Fin n), ‖P σ‖ = ‖hf.toLp f‖ := fun σ ↦ by
    rw [Lp.norm_toLp, Lp.norm_toLp, (memLp_permCoord_config σ hf).2]
  rw [toLp_symmetrizeFn_eq_smul_sum hf, norm_smul]
  have hnorm_fac : ‖(((Nat.factorial n : ℝ)⁻¹ : ℂ))‖ = (Nat.factorial n : ℝ)⁻¹ := by
    push_cast; simp [norm_inv]
  rw [hnorm_fac]
  calc (Nat.factorial n : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin n), P σ‖
      ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖P σ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ P) (by positivity)
    _ = (Nat.factorial n : ℝ)⁻¹ * ((Nat.factorial n : ℝ) * ‖hf.toLp f‖) := by
        simp [P, hP_norm, Fintype.card_perm]
    _ = ‖hf.toLp f‖ := by
        have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hne]

/-- Continuous linear boson symmetrization operator $\hat{\mathcal{S}}_n$ on `SectorHilbert n`. -/
def symmetrizeSector (n : ℕ) : SectorHilbert n →L[ℂ] SectorHilbert n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_symmetrizeFn (Lp.memLp f)).toLp (symmetrizeFn n f)
      map_add' := fun f g ↦ toLp_add_of_ae _ _ _ <|
        (symmetrizeFn_congr_ae (Lp.coeFn_add f g)).mono fun x hx ↦ by
          rw [hx, symmetrizeFn_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]; exact toLp_smul_of_ae c _ _ <|
          (symmetrizeFn_congr_ae (Lp.coeFn_smul c f)).mono fun x hx ↦ by
            rw [hx, symmetrizeFn_smul, Pi.smul_apply] }
    1 (fun f ↦ by
      rw [one_mul]; exact (norm_symmetrizeFn_toLp_le (Lp.memLp f)).trans_eq (by rw [Lp.toLp_coeFn]))

/-- Almost-everywhere characterization of `symmetrizeSector`. -/
theorem coeFn_symmetrizeSector (n : ℕ) (f : SectorHilbert n) :
    symmetrizeSector n f =ᵐ[volume] symmetrizeFn n f :=
  MemLp.coeFn_toLp (memLp_symmetrizeFn (Lp.memLp f))

/-- Contractivity of `symmetrizeSector`: $\|\hat{\mathcal{S}}_n f\| \le \|f\|$. -/
theorem norm_symmetrizeSector_le (n : ℕ) (f : SectorHilbert n) : ‖symmetrizeSector n f‖ ≤ ‖f‖ :=
  (norm_symmetrizeFn_toLp_le (Lp.memLp f)).trans_eq (by rw [Lp.toLp_coeFn])

/-- Idempotence of `symmetrizeSector`: $\hat{\mathcal{S}}_n^2 = \hat{\mathcal{S}}_n$. -/
@[simp] theorem symmetrizeSector_idem (n : ℕ) (f : SectorHilbert n) :
    symmetrizeSector n (symmetrizeSector n f) = symmetrizeSector n f := by
  apply Lp.ext
  filter_upwards [coeFn_symmetrizeSector n (symmetrizeSector n f), coeFn_symmetrizeSector n f,
    symmetrizeFn_congr_ae (coeFn_symmetrizeSector n f)] with x h1 h2 h3
  rw [h1, h3, symmetrizeFn_idem, h2]

/-- Self-adjointness of `symmetrizeSector` on `SectorHilbert n`:
$\langle \hat{\mathcal{S}}_n f \mid g \rangle = \langle f \mid \hat{\mathcal{S}}_n g \rangle$. -/
theorem inner_symmetrizeSector_eq_right (n : ℕ) (f g : SectorHilbert n) :
    inner ℂ (symmetrizeSector n f) g = inner ℂ f (symmetrizeSector n g) := by
  let Pf : Equiv.Perm (Fin n) → SectorHilbert n := fun σ ↦
    (memLp_permCoord_config σ (Lp.memLp f)).1.toLp (fun x ↦ f (permCoord σ x.1, x.2))
  let Pg : Equiv.Perm (Fin n) → SectorHilbert n := fun σ ↦
    (memLp_permCoord_config σ (Lp.memLp g)).1.toLp (fun x ↦ g (permCoord σ x.1, x.2))
  have hconj : starRingEnd ℂ (((Nat.factorial n : ℝ)⁻¹ : ℂ)) = ((Nat.factorial n : ℝ)⁻¹ : ℂ) := by
    push_cast; simp
  change inner ℂ ((memLp_symmetrizeFn (Lp.memLp f)).toLp (symmetrizeFn n f)) g =
    inner ℂ f ((memLp_symmetrizeFn (Lp.memLp g)).toLp (symmetrizeFn n g))
  rw [toLp_symmetrizeFn_eq_smul_sum (Lp.memLp f), toLp_symmetrizeFn_eq_smul_sum (Lp.memLp g),
    inner_smul_left, inner_smul_right, hconj, sum_inner, inner_sum]; congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin n), inner ℂ (Pf σ) g = inner ℂ f (Pg σ.symm) := fun σ ↦ by
    rw [sector_inner_eq_integral, sector_inner_eq_integral]
    have hL_ae : (fun x : ConfigSpace n ↦ starRingEnd ℂ (Pf σ x) * g x) =ᵐ[volume]
        fun x ↦ starRingEnd ℂ (f (permCoord σ x.1, x.2)) * g x :=
      (MemLp.coeFn_toLp (memLp_permCoord_config σ (Lp.memLp f)).1).mono fun x hx ↦ by
        change Pf σ x = f (permCoord σ x.1, x.2) at hx; dsimp only; rw [hx]
    have hR_ae : (fun x : ConfigSpace n ↦ starRingEnd ℂ (f x) * Pg σ.symm x) =ᵐ[volume]
        fun x ↦ starRingEnd ℂ (f x) * g (permCoord σ.symm x.1, x.2) :=
      (MemLp.coeFn_toLp (memLp_permCoord_config σ.symm (Lp.memLp g)).1).mono fun x hx ↦ by
        change Pg σ.symm x = g (permCoord σ.symm x.1, x.2) at hx; dsimp only; rw [hx]
    have hL_aesm : AEStronglyMeasurable
        (fun x : ConfigSpace n ↦ starRingEnd ℂ (f (permCoord σ x.1, x.2)) * g x) volume :=
      (continuous_star.comp_aestronglyMeasurable
        (memLp_permCoord_config σ (Lp.memLp f)).1.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable g)
    rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae,
      ← integral_comp_mp (measurePreserving_permCoord_config σ.symm) hL_aesm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [permCoord_self_symm])
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun τ ↦ inner ℂ f (Pg τ)

/-- Continuous linear boson symmetrization projection
$\hat{\mathcal{S}} : \mathbf{H} \to \mathbf{H}$ acting sectorwise as
$(\hat{\mathcal{S}} \psi)_n = \hat{\mathcal{S}}_n \psi_n$. -/
def symmetrizeFock : FockHilbert →L[ℂ] FockHilbert :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ symmetrizeSector n (ψ n),
        (lp.memℓp ψ).mono' fun n ↦ norm_symmetrizeSector_le n (ψ n)⟩
      map_add' := fun ψ φ ↦ lp.ext (funext fun n ↦ (symmetrizeSector n).map_add (ψ n) (φ n))
      map_smul' := fun c ψ ↦ lp.ext (funext fun n ↦ (symmetrizeSector n).map_smul c (ψ n)) }
    1 (fun ψ ↦ by rw [one_mul]; exact lp.norm_mono two_ne_zero fun n ↦ norm_symmetrizeSector_le n _)

@[simp] theorem symmetrizeFock_apply (ψ : FockHilbert) (n : ℕ) :
    symmetrizeFock ψ n = symmetrizeSector n (ψ n) := by rfl

/-- Contractivity of $\hat{\mathcal{S}}$ on $\mathbf{H}$:
$\|\hat{\mathcal{S}} \psi\| \le \|\psi\|$. -/
theorem norm_symmetrizeFock_le (ψ : FockHilbert) : ‖symmetrizeFock ψ‖ ≤ ‖ψ‖ :=
  lp.norm_mono two_ne_zero fun n ↦ norm_symmetrizeSector_le n (ψ n)

/-- Operator norm bound $\|\hat{\mathcal{S}}\| \le 1$. -/
theorem norm_symmetrizeFock_opNorm_le : ‖symmetrizeFock‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [one_mul]; exact norm_symmetrizeFock_le ψ

/-- Idempotence of $\hat{\mathcal{S}}$ on $\mathbf{H}$:
$\hat{\mathcal{S}}(\hat{\mathcal{S}} \psi) = \hat{\mathcal{S}} \psi$. -/
@[simp] theorem symmetrizeFock_idem (ψ : FockHilbert) :
    symmetrizeFock (symmetrizeFock ψ) = symmetrizeFock ψ :=
  lp.ext (funext fun n ↦ symmetrizeSector_idem n (ψ n))

/-- Symmetry of $\hat{\mathcal{S}}$ on $\mathbf{H}$:
$\langle \hat{\mathcal{S}} \phi \mid \psi \rangle =
\langle \phi \mid \hat{\mathcal{S}} \psi \rangle$. -/
theorem inner_symmetrizeFock_eq_right (φ ψ : FockHilbert) :
    inner ℂ (symmetrizeFock φ) ψ = inner ℂ φ (symmetrizeFock ψ) := by
  rw [fock_inner_eq_tsum, fock_inner_eq_tsum]
  congr 1; ext n; exact inner_symmetrizeSector_eq_right n (φ n) (ψ n)

/-- `symmetrizeFock` is a self-adjoint bounded linear operator on $\mathbf{H}$. -/
theorem isSelfAdjoint_symmetrizeFock : IsSelfAdjoint symmetrizeFock := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; exact inner_symmetrizeFock_eq_right

/-- Orthogonal-projection inner-product identity (`main.tex` line 2804):
$\langle \hat{\mathcal{S}} \phi \mid \hat{\mathcal{S}} \psi \rangle =
\langle \hat{\mathcal{S}} \phi \mid \psi \rangle$. -/
theorem inner_symmetrizeFock_self_left (φ ψ : FockHilbert) :
    inner ℂ (symmetrizeFock φ) (symmetrizeFock ψ) = inner ℂ (symmetrizeFock φ) ψ := by
  rw [← inner_symmetrizeFock_eq_right, symmetrizeFock_idem]

private def liftPermAt {n : ℕ} (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' r).symm)

private def liftPermEquivLeft {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun p ↦ liftPermAt i p.1 p.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ⟨r₁, τ₁⟩ ⟨r₂, τ₂⟩ h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
    have hr : r₁ = r₂ := by simpa [liftPermAt] using Equiv.congr_fun h i
    subst hr; refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    simpa [liftPermAt] using Equiv.congr_fun h (i.succAbove j)

private def liftPermEquivRight {n : ℕ} (r : Fin (n + 1)) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun p ↦ liftPermAt p.1 r p.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ⟨i₁, τ₁⟩ ⟨i₂, τ₂⟩ h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
    have hi : i₁ = i₂ := by
      have hsymm := Equiv.congr_fun (Equiv.symm_bijective.injective.eq_iff.mpr h) r
      have hs1 : liftPermAt i₁ r τ₁ i₁ = r := by simp [liftPermAt]
      have hs2 : liftPermAt i₂ r τ₂ i₂ = r := by simp [liftPermAt]
      rwa [(liftPermAt i₁ r τ₁).symm_apply_eq.mpr hs1.symm,
        (liftPermAt i₂ r τ₂).symm_apply_eq.mpr hs2.symm] at hsymm
    subst hi; refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    simpa [liftPermAt] using Equiv.congr_fun h (i₁.succAbove j)

private theorem removeCoord_permCoord_liftPermAt {n : ℕ} (i r : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (k : PhotonMomenta (n + 1)) :
    removeCoord i (permCoord (liftPermAt i r τ) k) = permCoord τ (removeCoord r k) := by
  funext j; simp [liftPermAt]

private theorem permCoord_liftPermAt_insertCoord {n : ℕ} (i r : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (q : Vec3) (k : PhotonMomenta n) :
    permCoord (liftPermAt i r τ) (insertCoord r q k) = insertCoord i q (permCoord τ k) := by
  funext l; by_cases hli : l = i
  · subst hli; simp [liftPermAt]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli; simp [liftPermAt]

/-- **Commutation of Boson Symmetrization with Photon Creation**:
$\hat{\mathcal{S}}_{n+1} (\hat A^+_n f) = \hat A^+_n (\hat{\mathcal{S}}_n f)$ pointwise
everywhere. -/
theorem symmetrizeFn_aPlusSector (n : ℕ) (f : ConfigSpace n → ℂ) :
    symmetrizeFn (n + 1) (aPlusSector n f) = aPlusSector n (symmetrizeFn n f) := by
  ext ⟨k, p⟩
  rw [symmetrizeFn_apply, aPlusSector_apply]; simp_rw [aPlusSector_apply]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (n + 1),
      (∑ σ : Equiv.Perm (Fin (n + 1)), aPlusTerm n i f (permCoord σ k, p)) =
        ∑ r : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
          (((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖k r‖)⁻¹ : ℝ) : ℂ) *
            f (permCoord τ (removeCoord r k), p + k r) := fun i ↦ by
    rw [← Equiv.sum_comp (liftPermEquivLeft i), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    change aPlusTerm n i f (permCoord (liftPermAt i r τ) k, p) = _
    rw [aPlusTerm_apply]; dsimp only
    rw [permCoord_apply, show liftPermAt i r τ i = r by simp [liftPermAt],
      removeCoord_permCoord_liftPermAt]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (((Nat.factorial (n + 1) : ℝ)⁻¹ : ℂ)) * ((n + 1 : ℕ) : ℂ) =
      ((Nat.factorial n : ℝ)⁻¹ : ℂ) := by
    rw [Nat.factorial_succ]
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [h1, h2]
  rw [← mul_assoc, hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [aPlusTerm_apply, symmetrizeFn_apply]; simp only [← Finset.mul_sum]; ring

/-- If the annihilation fiber integrals of $f : \mathrm{ConfigSpace}\,(n + 1) \to \mathbb{C}$ exist
almost everywhere for every coordinate index $i$, then they also exist almost everywhere after any
photon permutation $\sigma \in S_{n+1}$. -/
theorem ae_integrable_permCoord_insertCoord_of_ae_integrable {n : ℕ} {f : ConfigSpace (n + 1) → ℂ}
    (hf : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i q x.1, x.2 - q)) volume)
    (σ : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (permCoord σ (insertCoord r q x.1), x.2 - q)) volume := by
  let p := (liftPermEquivRight r).symm σ
  have hσ : σ = liftPermAt p.1 r p.2 := by change σ = liftPermEquivRight r p; simp [p]
  have hmp := (measurePreserving_permCoord_config p.2).quasiMeasurePreserving
  filter_upwards [hmp.tendsto_ae.eventually (hf p.1)] with x hx
  rw [hσ]; simpa [permCoord_liftPermAt_insertCoord] using hx

/-- Annihilation fiber integrability is preserved by `symmetrizeSector (n + 1)`. -/
theorem ae_integrable_symmetrizeSector_of_ae_integrable {n : ℕ} {g : SectorHilbert (n + 1)}
    (hg : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g (insertCoord i q x.1, x.2 - q)) volume)
    (r : Fin (n + 1)) :
    ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      (symmetrizeSector (n + 1) g) (insertCoord r q x.1, x.2 - q)) volume := by
  have hcoe_prod := (measurePreserving_insertCoord_sub r).quasiMeasurePreserving.ae_eq_comp
    (coeFn_symmetrizeSector (n + 1) g)
  filter_upwards [ae_ae_of_ae_prod hcoe_prod, eventually_all.mpr fun σ ↦
    ae_integrable_permCoord_insertCoord_of_ae_integrable hg σ r] with x hxq hσ
  refine ((integrable_finsetSum Finset.univ fun σ _ ↦ hσ σ).const_mul
    (((Nat.factorial (n + 1) : ℝ)⁻¹ : ℂ))).congr ?_
  filter_upwards [hxq] with q hq
  dsimp only [Function.comp_apply] at hq
  rw [hq, symmetrizeFn_apply, ← Finset.mul_sum, ← mul_assoc,
    mul_comm ((((Nat.factorial (n + 1) : ℝ)⁻¹ : ℂ))), mul_assoc]

/-- **Commutation of Boson Symmetrization with Photon Annihilation**: when the annihilation fibers
of $f$ are integrable almost everywhere for every coordinate index $i$,
$\hat{\mathcal{S}}_n (\hat A^-_{n+1} f) = \hat A^-_{n+1} (\hat{\mathcal{S}}_{n+1} f)$ almost
everywhere. -/
theorem symmetrizeFn_aMinusSector_ae {n : ℕ} {f : ConfigSpace (n + 1) → ℂ}
    (hf : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i q x.1, x.2 - q)) volume) :
    symmetrizeFn n (aMinusSector n f) =ᵐ[volume] aMinusSector n (symmetrizeFn (n + 1) f) := by
  filter_upwards [eventually_all.mpr fun r ↦ eventually_all.mpr fun σ ↦
    ae_integrable_permCoord_insertCoord_of_ae_integrable hf σ r] with x hx
  rw [aMinusSector_apply]
  have hr_eq : ∀ r : Fin (n + 1), aMinusTerm n r (symmetrizeFn (n + 1) f) x =
      (((Nat.factorial (n + 1) : ℝ)⁻¹ : ℂ)) * ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        aMinusTerm n i f (permCoord τ x.1, x.2) := fun r ↦ by
    rw [aMinusTerm_apply]
    have hfun : (fun q : Vec3 ↦
          (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * symmetrizeFn (n + 1) f (insertCoord r q x.1, x.2 - q)) =
        fun q : Vec3 ↦ (((Nat.factorial (n + 1) : ℝ)⁻¹ : ℂ)) *
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
            (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * f (permCoord σ (insertCoord r q x.1), x.2 - q) := by
      ext q; rw [symmetrizeFn_apply, ← Finset.mul_sum, ← mul_assoc,
        mul_comm ((((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ)), mul_assoc]
    rw [hfun, integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hx r σ,
      ← mul_assoc, mul_comm ((((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ)), mul_assoc,
      Finset.mul_sum, ← Equiv.sum_comp (liftPermEquivRight r), Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    change (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) * (∫ q : Vec3, (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      f (permCoord (liftPermAt i r τ) (insertCoord r q x.1), x.2 - q)) = _
    simp_rw [permCoord_liftPermAt_insertCoord]
    exact (aMinusTerm_apply n i f (permCoord τ x.1, x.2)).symm
  simp_rw [hr_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfac : ((n + 1 : ℕ) : ℂ) * (((Nat.factorial (n + 1) : ℝ)⁻¹ : ℂ)) =
      ((Nat.factorial n : ℝ)⁻¹ : ℂ) := by
    rw [Nat.factorial_succ]
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [h1, h2]
  rw [← mul_assoc, hfac, symmetrizeFn_apply]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ aMinusSector_apply n f (permCoord τ x.1, x.2)

private theorem symmetrizeFn_indicator_prod {n : ℕ} {X : Set (PhotonMomenta n)}
    (hX : ∀ (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n), permCoord σ k ∈ X ↔ k ∈ X)
    (f : ConfigSpace n → ℂ) :
    symmetrizeFn n ((X ×ˢ (Set.univ : Set Vec3)).indicator f) =
      (X ×ˢ (Set.univ : Set Vec3)).indicator (symmetrizeFn n f) := by
  ext ⟨k, p⟩; by_cases hk : k ∈ X <;>
    simp [symmetrizeFn_apply, Set.indicator_of_mem, Set.indicator_of_notMem, hk, hX]

/-- `symmetrizeFn n` commutes pointwise with `indicatorT n` because $F_n$ is permutation
symmetric. -/
theorem symmetrizeFn_indicatorT (n : ℕ) (f : ConfigSpace n → ℂ) :
    symmetrizeFn n (indicatorT n f) = indicatorT n (symmetrizeFn n f) := by
  rw [indicatorT_def, indicatorT_def]
  exact symmetrizeFn_indicator_prod (fun σ k ↦ mem_setF_permCoord σ k) f

/-- `symmetrizeFn n` commutes pointwise with `indicatorTCompl n`. -/
theorem symmetrizeFn_indicatorTCompl (n : ℕ) (f : ConfigSpace n → ℂ) :
    symmetrizeFn n (indicatorTCompl n f) = indicatorTCompl n (symmetrizeFn n f) := by
  rw [indicatorTCompl_def, indicatorTCompl_def]
  exact symmetrizeFn_indicator_prod (fun σ k ↦ not_congr (mem_setF_permCoord σ k)) f

/-- Sectorwise commutation of `aOpFockFn` with `symmetrizeFock` under annihilation fiber
integrability: $(\hat A (\hat{\mathcal{S}} \psi))_n = \hat{\mathcal{S}}_n ((\hat A \psi)_n)$
almost everywhere. -/
theorem aOpFockFn_symmetrizeFock_ae {ψ : FockHilbert}
    (hψ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (n : ℕ) : aOpFockFn (symmetrizeFock ψ) n =ᵐ[volume] symmetrizeFn n (aOpFockFn ψ n) := by
  rw [aOpFockFn_def, aOpFockFn_def]
  refine (aOpSector_congr_ae (fun k ↦ coeFn_symmetrizeSector k (ψ k)) n).trans ?_
  cases n with
  | zero =>
    rw [aOpSector_zero, aOpSector_zero]; exact (symmetrizeFn_aMinusSector_ae (hψ_int 0)).symm
  | succ m =>
    have hfun_eq : aOpSector (fun k ↦ (ψ k : ConfigSpace k → ℂ)) (m + 1) =
        aPlusSector m (ψ m) + aMinusSector (m + 1) (ψ (m + 2)) := funext (aOpSector_succ _ m)
    filter_upwards [(symmetrizeFn_aMinusSector_ae (hψ_int (m + 1))).symm] with x hx
    rw [aOpSector_succ, hfun_eq, symmetrizeFn_add, Pi.add_apply,
      symmetrizeFn_aPlusSector m (ψ m), hx]

private theorem summable_eLpNorm_sq_of_ae_symmetrizeFn {d : ℕ → ℕ}
    {u v : ∀ n : ℕ, ConfigSpace (d n) → ℂ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hae : ∀ n, v n =ᵐ[volume] symmetrizeFn (d n) (u n))
    (hsum : Summable (fun n : ℕ ↦ (eLpNorm (u n) 2 volume).toReal ^ 2)) :
    (∀ n, MemLp (v n) 2 volume) ∧ Summable (fun n : ℕ ↦ (eLpNorm (v n) 2 volume).toReal ^ 2) := by
  refine ⟨fun n ↦ (memLp_symmetrizeFn (hu n)).ae_eq (hae n).symm,
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum⟩
  have : (eLpNorm (v n) 2 volume).toReal ≤ (eLpNorm (u n) 2 volume).toReal := by
    rw [eLpNorm_congr_ae (hae n), ← Lp.norm_toLp _ (memLp_symmetrizeFn (hu n)),
      ← Lp.norm_toLp _ (hu n)]
    exact norm_symmetrizeFn_toLp_le (hu n)
  gcongr

/-- `symmetrizeFock` maps $V$ into $V$ unconditionally. -/
theorem inDomainV_symmetrizeFock {ψ : FockHilbert} (hψ : inDomainV ψ) :
    inDomainV (symmetrizeFock ψ) := by
  rw [inDomainV_iff] at hψ ⊢
  refine summable_eLpNorm_sq_of_ae_symmetrizeFn hψ.1 (fun n ↦ ?_) hψ.2
  rw [vSectorFn_eq_indicatorT_aPlusSector, vSectorFn_eq_indicatorT_aPlusSector]
  have h1 : indicatorT (n + 1) (aPlusSector n (symmetrizeFock ψ n)) =ᵐ[volume]
      indicatorT (n + 1) (aPlusSector n (symmetrizeFn n (ψ n))) := by
    rw [indicatorT_def, indicatorT_def]
    exact (aPlusSector_congr_ae (coeFn_symmetrizeSector n (ψ n))).indicator
  exact h1.trans (Eventually.of_forall fun x ↦ by
    rw [← symmetrizeFn_aPlusSector, ← symmetrizeFn_indicatorT])

/-- `symmetrizeFock` maps $U$ into $U$ whenever the annihilation fiber integrals of $\psi$ exist
almost everywhere. -/
theorem inDomainU_symmetrizeFock {ψ : FockHilbert}
    (hψ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (hψ : inDomainU ψ) : inDomainU (symmetrizeFock ψ) := by
  rw [inDomainU_iff] at hψ ⊢
  exact summable_eLpNorm_sq_of_ae_symmetrizeFn hψ.1 (aOpFockFn_symmetrizeFock_ae hψ_int) hψ.2

/-- `symmetrizeFock` preserves $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ whenever the
annihilation fiber integrals of $\psi$ exist almost everywhere (`main.tex` line 2800). -/
theorem inDomainH_symmetrizeFock {ψ : FockHilbert}
    (hψ_int : ∀ n : ℕ, ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord i q x.1, x.2 - q)) volume)
    (hψ : inDomainH ψ) : inDomainH (symmetrizeFock ψ) := by
  rw [inDomainH_iff] at hψ ⊢
  exact ⟨inDomainV_symmetrizeFock hψ.1, inDomainU_symmetrizeFock hψ_int hψ.2⟩

/-- Closed bosonic symmetric subspace
$\mathbf{H}_{\mathrm{sym}} = \ker(I - \hat{\mathcal{S}}) \subseteq \mathbf{H}$. -/
def symFockSubmodule : Submodule ℂ FockHilbert :=
  LinearMap.ker (ContinuousLinearMap.id ℂ FockHilbert - symmetrizeFock).toLinearMap

theorem symFockSubmodule_def :
    symFockSubmodule =
      LinearMap.ker (ContinuousLinearMap.id ℂ FockHilbert - symmetrizeFock).toLinearMap := by rfl

/-- Membership in `symFockSubmodule` is equivalent to invariance under `symmetrizeFock`. -/
@[simp] theorem mem_symFockSubmodule_iff (ψ : FockHilbert) :
    ψ ∈ symFockSubmodule ↔ symmetrizeFock ψ = ψ := by
  rw [symFockSubmodule_def, LinearMap.mem_ker]
  change ψ - symmetrizeFock ψ = 0 ↔ symmetrizeFock ψ = ψ; rw [sub_eq_zero, eq_comm]

/-- Membership in `symFockSubmodule` is equivalent to almost-everywhere invariance of every
$n$-photon sector component under all coordinate permutations $\sigma \in S_n$. -/
theorem mem_symFockSubmodule_iff_permCoord (ψ : FockHilbert) :
    ψ ∈ symFockSubmodule ↔ ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      (fun x : ConfigSpace n ↦ ψ n (permCoord σ x.1, x.2)) =ᵐ[volume] ψ n := by
  rw [mem_symFockSubmodule_iff]; refine ⟨fun h n σ ↦ ?_, fun h ↦ lp.ext (funext fun n ↦ ?_)⟩
  · have hn : symmetrizeSector n (ψ n) = ψ n := by
      simpa using congrArg (fun φ : FockHilbert ↦ φ n) h
    have hae : symmetrizeFn n (ψ n) =ᵐ[volume] ψ n := by
      have hcoe := (coeFn_symmetrizeSector n (ψ n)).symm; rwa [hn] at hcoe
    have hcomp := (measurePreserving_permCoord_config σ).quasiMeasurePreserving.ae_eq_comp hae
    exact hcomp.symm.trans
      ((EventuallyEq.of_eq (funext fun x ↦ symmetrizeFn_permCoord n (ψ n) σ x)).trans hae)
  · rw [symmetrizeFock_apply]; refine toLp_eq_of_ae (memLp_symmetrizeFn (Lp.memLp (ψ n))) ?_
    filter_upwards [eventually_all.mpr fun σ ↦ h n σ] with x hx
    rw [symmetrizeFn_apply]; simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have hpos : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- `symFockSubmodule` is closed in `FockHilbert`. -/
theorem isClosed_symFockSubmodule : IsClosed (symFockSubmodule : Set FockHilbert) := by
  have heq : (symFockSubmodule : Set FockHilbert) =
      (ContinuousLinearMap.id ℂ FockHilbert - symmetrizeFock) ⁻¹' {0} := by
    ext ψ; simp [symFockSubmodule_def]
  rw [heq]
  exact isClosed_singleton.preimage
    (ContinuousLinearMap.id ℂ FockHilbert - symmetrizeFock).continuous

instance instCompleteSpaceSymFockSubmodule : CompleteSpace symFockSubmodule :=
  isClosed_symFockSubmodule.completeSpace_coe

instance instHasOrthogonalProjectionSymFockSubmodule :
    symFockSubmodule.HasOrthogonalProjection := inferInstance

/-- The orthogonal Hilbert projection onto the bosonic subspace `symFockSubmodule` equals
`symmetrizeFock`. -/
@[simp] theorem starProjection_symFockSubmodule_apply (ψ : FockHilbert) :
    symFockSubmodule.starProjection ψ = symmetrizeFock ψ :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_symFockSubmodule_iff _).mpr (symmetrizeFock_idem ψ)) fun φ hφ ↦ by
      rw [mem_symFockSubmodule_iff] at hφ
      rw [inner_sub_left, inner_symmetrizeFock_eq_right, hφ, sub_self]

end Papers.arxiv_2311_12870
end
end
