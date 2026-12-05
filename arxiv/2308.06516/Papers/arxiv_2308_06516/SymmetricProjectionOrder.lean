module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06516.SymmetricProjection

/-!
# Corollary 5: Structure Preservation and Arbitrary-Order Monoimplicit Symplectic Methods

Formalization of Corollary 5 (`extendedrk.tex` lines 247–253) of Robert I McLachlan,
*"Runge--Kutta methods determined from extended phase space methods for Hamiltonian systems"*,
`arXiv:2308.06516v1`: preservation of arbitrary affine symmetries, quadratic first integrals, and
constant symplectic structures by Ohsawa's symmetric projection extended Runge–Kutta methods, and
existence of monoimplicit symplectic Runge–Kutta methods of arbitrarily high even order
$2(m + 1)$ via iterated Yoshida compositions of leapfrog steps.

## Main declarations

- `Papers.arxiv_2308_06516.symmetricProjection_preserves_affine_and_quadratic_and_symplectic`:
  Corollary 5 part 1 (affine equivariance, quadratic invariant preservation, and smooth local
  symplectic step maps).
- `Papers.arxiv_2308_06516.leapfrogToAlternatingWeights`,
  `Papers.arxiv_2308_06516.alternatingDuplicatedStep_leapfrogToAlternatingWeights`:
  exact equivalence between leapfrog compositions and alternating flow compositions.
- `Papers.arxiv_2308_06516.symmetricProjectionReducedTableau_order_of_composeStep`,
  `Papers.arxiv_2308_06516.exists_monoimplicit_symplectic_arbitrary_order`: Corollary 5 part 2
  (existence of monoimplicit symplectic Runge–Kutta methods of every even order $2(m + 1)$).
-/

@[expose] public section

open scoped ContDiff Topology Matrix

namespace Papers.arxiv_2308_06516

section ArbitraryOrderMethods

/-- **Corollary 5 Part 1 (`extendedrk.tex` lines 249–250)**: for every `s`-stage alternating
composition weight vector `a : Fin s → ℝ`, the extended Runge–Kutta tableau
`symmetricProjectionExtendedTableau a` preserves arbitrary affine symmetries, preserves arbitrary
symmetric bilinear quadratic first integrals, and induces smooth local symplectic step maps on any
real Banach space for any $C^\infty$ infinitesimally symplectic vector field. -/
theorem symmetricProjection_preserves_affine_and_quadratic_and_symplectic {s : ℕ}
    (a : Fin s → ℝ) :
    let T := symmetricProjectionExtendedTableau a
    (∀ {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
      (A : E₁ →ₗ[ℝ] E₂) (b₀ : E₂) (f : E₁ → E₁) (g : E₂ → E₂),
      (∀ x : E₁, g (A x + b₀) = A (f x)) →
      ∀ (h : ℝ) (z₀ z₁ : E₁),
        T.IsExtendedStep f h z₀ z₁ → T.IsExtendedStep g h (A z₀ + b₀) (A z₁ + b₀)) ∧
    (∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
      (C : E → E → ℝ),
      (∀ x y z, C (x + y) z = C x z + C y z) →
      (∀ x y z, C x (y + z) = C x y + C x z) →
      (∀ (r : ℝ) x y, C (r • x) y = r * C x y) →
      (∀ (r : ℝ) x y, C x (r • y) = r * C x y) →
      (∀ x y, C x y = C y x) →
      ∀ {f : E → E}, (∀ z : E, C z (f z) = 0) →
      ∀ {h : ℝ} {z₀ z₁ : E},
      T.IsExtendedStep f h z₀ z₁ → C z₁ z₁ = C z₀ z₀) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {Ω : E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}, IsOpen U → ∀ {f : E → E},
      ContDiff ℝ ∞ f →
      (∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0) →
      ∀ {z₀ : E}, z₀ ∈ U →
      ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ∃ Φ : E → E,
        ContDiffAt ℝ ∞ Φ z₀ ∧
        (∀ᶠ z in 𝓝 z₀, T.IsExtendedStep f h z (Φ z)) ∧
        ∀ ξ η : E, Ω (fderiv ℝ Φ z₀ ξ) (fderiv ℝ Φ z₀ η) = Ω ξ η) := by
  dsimp only
  let T := symmetricProjectionExtendedTableau a
  have haux : IsUnit (T.auxConstraintBlock (Nat.le_succ s)).det := by
    have hsub : Subsingleton (Fin (s + 1 - s)) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    have hdet : (T.auxConstraintBlock (Nat.le_succ s)).det = -4 := by
      rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, by omega⟩]
      simp [T, ExtendedRKTableau.auxConstraintBlock_apply, ExtendedRKTableau.auxIndex_def]
    rw [hdet]
    exact IsUnit.mk0 (-4 : ℝ) (by norm_num)
  have hb : ∀ i : Fin (s + 1), s ≤ i.1 → T.weights i = 0 := fun i hi ↦ by
    have hnot : ¬ i.1 < s := Nat.not_lt.mpr hi
    simp [T, hnot]
  have hV := T.isNullspaceBasis_canonicalNullspaceMatrix (Nat.le_succ s) haux
  have hVMV : (T.canonicalNullspaceMatrix (Nat.le_succ s))ᵀ * T.symplecticMatrix *
      T.canonicalNullspaceMatrix (Nat.le_succ s) = 0 := by
    rw [← T.toButcherTableau_isSymplecticTableau_iff_nullspace_symplecticMatrix
      (Nat.le_succ s) haux hV hb,
      toButcherTableau_symmetricProjectionExtendedTableau]
    exact symmetricProjectionReducedTableau_isSymplecticTableau a
  refine ⟨?_, ?_, ?_⟩
  · intro E₁ E₂ _ _ _ _ A b₀ f g hfg h z₀ z₁ hstep
    let α : E₁ →ᵃ[ℝ] E₂ :=
      { toFun := fun x ↦ A x + b₀
        linear := A
        map_vadd' := fun p v ↦ by simp [vadd_eq_add, map_add]; module }
    exact hstep.map_affine α hfg
  · intro E _ _ C hCal hCar hCsl hCsr hCsymm f hf_inv h z₀ z₁ hstep
    obtain ⟨Z, k, hsol, rfl⟩ := ExtendedRKTableau.isExtendedStep_iff.mp hstep
    let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ C hCal hCsl hCar hCsr
    exact T.preserves_quadratic_of_nullspace_symplecticMatrix (Nat.le_succ s) hV hb hVMV
      B hCsymm hf_inv hsol
  · intro E _ _ _ Ω U hU f hf hsymp z₀ hz₀
    exact T.eventually_omega_fderiv_localExtendedStep (Nat.le_succ s) haux hV hb hVMV
      hU hf hsymp hz₀

/-- Alternating time-step vector of length `2 * γ.length + 1` obtained by merging adjacent
`duplicatedFlowA` half-steps in a leapfrog composition `composeStep (duplicatedLeapfrog f) γ`. -/
noncomputable def leapfrogToAlternatingWeights (γ : List ℝ) : Fin (2 * γ.length + 1) → ℝ := fun i ↦
  if hm : i.1 % 2 = 1 then
    γ[i.1 / 2]'(by omega)
  else
    (1 / 2 : ℝ) *
      ((if hm0 : 0 < i.1 / 2 then γ[i.1 / 2 - 1]'(by omega) else 0) +
       (if hms : i.1 / 2 < γ.length then γ[i.1 / 2]'hms else 0))

/-- Merging adjacent `duplicatedFlowA` half-steps identifies `alternatingDuplicatedStep f
(leapfrogToAlternatingWeights γ)` with `SymmetricComposition.composeStep (duplicatedLeapfrog f)
γ`. -/
theorem alternatingDuplicatedStep_leapfrogToAlternatingWeights
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (f : Z → Z) (γ : List ℝ) (h : ℝ) (w : Z × Z) :
    alternatingDuplicatedStep f (leapfrogToAlternatingWeights γ) h w =
      SymmetricComposition.composeStep (duplicatedLeapfrog f) γ h w := by
  let a := leapfrogToAlternatingWeights γ
  have hprefix : ∀ (r : ℕ) (hrs : r ≤ γ.length),
      alternatingDuplicatedPrefix f a h (2 * r + 1) (by omega) w =
        duplicatedFlowA f
          ((1 / 2 : ℝ) * (if hr : r < γ.length then γ[r]'hr else 0) * h)
          (SymmetricComposition.composeStep (duplicatedLeapfrog f) (γ.take r) h w) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [alternatingDuplicatedPrefix_succ, alternatingDuplicatedPrefix_zero,
        alternatingFlowStep_def]
      simp only [↓reduceIte, List.take_zero, a, leapfrogToAlternatingWeights, lt_self_iff_false]
      rw [SymmetricComposition.composeStep_nil]
      congr 1
      by_cases hlen : 0 < γ.length <;> simp [hlen]
    | succ r ihr =>
      intro hrs
      have h2r2 : (2 * r + 2) % 2 = 0 := by omega
      have h2r1 : ¬ (2 * r + 1) % 2 = 0 := by omega
      have hstep_eq :
          alternatingDuplicatedPrefix f a h (2 * (r + 1) + 1) (by omega) w =
            alternatingFlowStep f (2 * r + 2) (a ⟨2 * r + 2, by omega⟩ * h)
              (alternatingFlowStep f (2 * r + 1) (a ⟨2 * r + 1, by omega⟩ * h)
                (alternatingDuplicatedPrefix f a h (2 * r + 1) (by omega) w)) :=
        (alternatingDuplicatedPrefix_succ f a h (2 * r + 2) (by omega) _).trans
          (congrArg _ (alternatingDuplicatedPrefix_succ f a h (2 * r + 1) (by omega) _))
      rw [hstep_eq, alternatingFlowStep_def, alternatingFlowStep_def]
      simp only [h2r2, h2r1, ↓reduceIte]
      rw [ihr (Nat.le_of_succ_le hrs)]
      have htake : SymmetricComposition.composeStep (duplicatedLeapfrog f) (γ.take (r + 1)) h w =
          duplicatedLeapfrog f (γ[r]'(by omega) * h)
            (SymmetricComposition.composeStep (duplicatedLeapfrog f) (γ.take r) h w) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        have hcomp_append : ∀ (l : List ℝ) (c : ℝ) (x : Z × Z),
            SymmetricComposition.composeStep (duplicatedLeapfrog f) (l ++ [c]) h x =
              duplicatedLeapfrog f (c * h)
                (SymmetricComposition.composeStep (duplicatedLeapfrog f) l h x) := by
          intro l
          induction l with
          | nil =>
            intro c x
            simp [SymmetricComposition.composeStep_cons, SymmetricComposition.composeStep_nil]
          | cons b l ihl =>
            intro c x
            simp only [List.cons_append, SymmetricComposition.composeStep_cons]
            exact ihl c (duplicatedLeapfrog f (b * h) x)
        exact hcomp_append (γ.take r) (γ[r]'(by omega)) w
      rw [htake]
      have ha_odd : a ⟨2 * r + 1, by omega⟩ = γ[r]'(by omega) := by
        simp [a, leapfrogToAlternatingWeights]
        congr 1; omega
      have ha_even : a ⟨2 * r + 2, by omega⟩ =
          (1 / 2 : ℝ) * (γ[r]'(by omega) +
            if hr1 : r + 1 < γ.length then γ[r + 1]'hr1 else 0) := by
        have hmod : ¬ (2 * r + 2) % 2 = 1 := by omega
        have hdiv : (2 * r + 2) / 2 = r + 1 := by omega
        simp [a, leapfrogToAlternatingWeights, hdiv]
      rw [ha_odd, ha_even]
      have hlt_r : r < γ.length := by omega
      simp only [hlt_r, ↓reduceDIte, duplicatedLeapfrog_def]
      generalize SymmetricComposition.composeStep (duplicatedLeapfrog f) (γ.take r) h w = p
      rcases p with ⟨z, zHat⟩
      simp only [duplicatedFlowA_apply, duplicatedFlowB_apply]
      refine Prod.ext ?_ ?_
      · by_cases hr1 : r + 1 < γ.length <;> simp only [hr1, ↓reduceDIte, mul_assoc] <;> module
      · simp only [mul_assoc]
  have hfull := hprefix γ.length (le_refl γ.length)
  rw [List.take_of_length_le (le_refl γ.length)] at hfull
  rw [alternatingDuplicatedStep_def, hfull]
  simp only [lt_self_iff_false, ↓reduceDIte, mul_zero, zero_mul]
  generalize SymmetricComposition.composeStep (duplicatedLeapfrog f) γ h w = p
  rcases p with ⟨z, zHat⟩
  simp [duplicatedFlowA_apply]

/-- **Order Transfer to Reduced Monoimplicit Symplectic Runge–Kutta Steps**: on any real Banach
space `Z` and any $C^\infty$ vector field `f : Z → Z`, if `composeStep (duplicatedLeapfrog f) γ`
has global smooth local order `p`, then the smooth local Runge–Kutta step map of
`symmetricProjectionReducedTableau (leapfrogToAlternatingWeights γ)` also has global smooth
local order `p` for `f`. -/
theorem symmetricProjectionReducedTableau_order_of_composeStep
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f : Z → Z} (hf : ContDiff ℝ ∞ f) {p : ℕ} {γ : List ℝ}
    (hΨ_ord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) p
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) γ)) (z₀ : Z) :
    let T := symmetricProjectionReducedTableau (leapfrogToAlternatingWeights γ)
    ∃ Yloc : ℝ × Z → Fin (2 * γ.length + 1) → Z,
      ContDiffAt ℝ ∞ Yloc (0, z₀) ∧
      Yloc (0, z₀) = (fun _ ↦ z₀) ∧
      (∀ᶠ q in 𝓝 (0, z₀), T.IsStageSolution f q.1 q.2 (Yloc q)) ∧
      ∀ (z : ℝ → Z), (∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ z u) → z 0 = z₀ →
        (∀ᶠ t in 𝓝 (0 : ℝ), deriv z t = f (z t)) →
        Asymptotics.IsBigO (𝓝 (0 : ℝ))
          (fun h ↦ T.stageOut f h z₀ (Yloc (h, z₀)) - z h) (fun h ↦ h ^ (p + 1)) := by
  dsimp only
  let a := leapfrogToAlternatingWeights γ
  let T := symmetricProjectionReducedTableau a
  let Ψ : ℝ → (Z × Z) → (Z × Z) := SymmetricComposition.composeStep (duplicatedLeapfrog f) γ
  have hΨ_cd : ContDiff ℝ ∞ (Function.uncurry Ψ) := contDiff_composeStep_duplicatedLeapfrog hf γ
  have hΨ0_id : ∀ w : Z × Z, Ψ 0 w = w := fun w ↦
    SymmetricComposition.composeStep_zero (duplicatedLeapfrog_zero f) γ w
  obtain ⟨Yloc, hY_cd, hY_base, hY_sol, _⟩ :=
    PaperLib.ButcherTableau.exists_contDiffAt_localStages T hf z₀
  refine ⟨Yloc, hY_cd, hY_base, hY_sol, fun z hz_cd hz0 hz_ode ↦ ?_⟩
  let wcurve : ℝ → Z × Z := fun t ↦ (z t, z t)
  have hw_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ wcurve u := by
    obtain ⟨u, hu, hzu⟩ := hz_cd
    exact ⟨u, hu, hzu.prodMk hzu⟩
  have hw_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv wcurve t = duplicatedVectorField f (wcurve t) := by
    obtain ⟨u, hu, hzu⟩ := hz_cd
    obtain ⟨r_u, hr_u, hru_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
    filter_upwards [hz_ode, Metric.ball_mem_nhds (0 : ℝ) hr_u] with t ht_ode ht_v
    have hz_diff : DifferentiableAt ℝ z t :=
      ((hzu.mono hru_sub).differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht_v)
    have hd : HasDerivAt wcurve (deriv z t, deriv z t) t :=
      hz_diff.hasDerivAt.prodMk hz_diff.hasDerivAt
    rw [hd.deriv, ht_ode]
    rfl
  have hΨ0_big := hΨ_ord (z₀, z₀) wcurve hw_cd (by simp [wcurve, hz0]) hw_ode
  have hΨ0_fst_big : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h ↦ (Ψ h (z₀, z₀)).1 - z h) (fun h ↦ h ^ (p + 1)) :=
    ((ContinuousLinearMap.fst ℝ Z Z).isBigO_comp _ _).trans hΨ0_big
  have hdefect0 : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h ↦ (Ψ h (z₀, z₀)).2 - (Ψ h (z₀, z₀)).1) (fun h ↦ h ^ (p + 1)) := by
    let L : (Z × Z) →L[ℝ] Z := ContinuousLinearMap.snd ℝ Z Z - ContinuousLinearMap.fst ℝ Z Z
    have h0 := (L.isBigO_comp _ _).trans hΨ0_big
    simpa [L, wcurve] using h0
  let μloc : ℝ → Z := fun h ↦
    h • ((1 / 4 : ℝ) • ∑ j : Fin (2 * γ.length + 1), altSlopeWeight a j • f (Yloc (h, z₀) j))
  have hμ_cd : ContDiffAt ℝ ∞ μloc 0 := by
    have hY0 : ContDiffAt ℝ ∞ (fun h : ℝ ↦ Yloc (h, z₀)) 0 :=
      hY_cd.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    refine contDiffAt_id.smul (contDiffAt_const.smul (ContDiffAt.sum fun j _ ↦ ?_))
    exact contDiffAt_const.smul (hf.contDiffAt.comp _ ((contDiffAt_pi.mp hY0) j))
  have hμ0 : μloc 0 = 0 := by simp [μloc]
  have hsol_h : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), T.IsStageSolution f h z₀ (Yloc (h, z₀)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hY_sol
  have hshift_eq : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      duplicatedShift (μloc h) (Ψ h (z₀ + μloc h, z₀ - μloc h)) =
        (T.stageOut f h z₀ (Yloc (h, z₀)), T.stageOut f h z₀ (Yloc (h, z₀))) := by
    filter_upwards [hsol_h] with h hh_sol
    have h0 := duplicatedShift_alternatingDuplicatedStep_of_stageSolution a f h z₀
      (Yloc (h, z₀)) hh_sol
    dsimp only at h0
    rw [alternatingDuplicatedStep_leapfrogToAlternatingWeights, duplicatedDiag_def] at h0
    exact h0
  let Φfst : ℝ → Z → Z := fun h μ ↦ (Ψ h (z₀ + μ, z₀ - μ)).1
  let G : ℝ → Z → Z := fun h μ ↦ (Ψ h (z₀ + μ, z₀ - μ)).2 - (Ψ h (z₀ + μ, z₀ - μ)).1
  have harg_cd : ContDiff ℝ ∞ (fun q : ℝ × Z ↦ (q.1, (z₀ + q.2, z₀ - q.2))) :=
    contDiff_fst.prodMk ((contDiff_const.add contDiff_snd).prodMk (contDiff_const.sub contDiff_snd))
  have hΨarg_cd : ContDiff ℝ ∞ (fun q : ℝ × Z ↦ Ψ q.1 (z₀ + q.2, z₀ - q.2)) :=
    hΨ_cd.comp harg_cd
  have hΦfst_cd : ContDiff ℝ ∞ (Function.uncurry Φfst) := contDiff_fst.comp hΨarg_cd
  have hG_cd : ContDiff ℝ ∞ (Function.uncurry G) :=
    (contDiff_snd.comp hΨarg_cd).sub (contDiff_fst.comp hΨarg_cd)
  let DG : ℝ → Z → (Z →L[ℝ] Z) := fun h μ ↦
    fderiv ℝ (Function.uncurry G) (h, μ) ∘L ContinuousLinearMap.inr ℝ ℝ Z
  have hDG_cd : ContDiff ℝ ∞ (Function.uncurry DG) :=
    (((ContinuousLinearMap.compL ℝ Z (ℝ × Z) Z).flip
      (ContinuousLinearMap.inr ℝ ℝ Z)).contDiff).comp
      ((hG_cd.fderiv_right (by simp)).comp (contDiff_fst.prodMk contDiff_snd))
  have hDG_eq : ∀ (h : ℝ) (μ : Z), fderiv ℝ (G h) μ = DG h μ := fun h μ ↦ by
    have hinr : HasFDerivAt (fun y : Z ↦ (h, y)) (ContinuousLinearMap.inr ℝ ℝ Z) μ := by
      have hp := (hasFDerivAt_const (𝕜 := ℝ) h μ).prodMk (hasFDerivAt_id μ)
      have heq : ContinuousLinearMap.prod (0 : Z →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ Z) =
          ContinuousLinearMap.inr ℝ ℝ Z := by ext v <;> simp
      rwa [heq] at hp
    exact (((hG_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp μ hinr).fderiv
  have hG0_fn : G 0 = fun μ : Z ↦ (-2 : ℝ) • μ := by
    ext μ; simp [G, hΨ0_id]; module
  have hDG00 : DG 0 0 = (-2 : ℝ) • ContinuousLinearMap.id ℝ Z := by
    rw [← hDG_eq 0 0, hG0_fn]
    exact ((hasFDerivAt_id (0 : Z)).const_smul (-2 : ℝ)).fderiv
  have hcont_DG : ContinuousAt (fun q : ℝ × Z ↦ ‖DG q.1 q.2 - DG 0 0‖) (0, 0) :=
    continuous_norm.continuousAt.comp
      (hDG_cd.continuous.sub continuous_const).continuousAt
  obtain ⟨r_G, hrG_pos, hrG_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_DG.tendsto.eventually (Iio_mem_nhds (by simp : ‖DG 0 0 - DG 0 0‖ < (1 : ℝ))))
  have hμ_tend : Filter.Tendsto μloc (𝓝 (0 : ℝ)) (𝓝 (0 : Z)) := by
    simpa [hμ0] using hμ_cd.continuousAt.tendsto
  have hμ_small : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ‖μloc h‖ < r_G := by
    filter_upwards [hμ_tend.eventually (Metric.ball_mem_nhds (0 : Z) hrG_pos)] with h hh
    simpa [dist_zero_right] using hh
  have hμ_big : Asymptotics.IsBigO (𝓝 (0 : ℝ)) μloc (fun h ↦ h ^ (p + 1)) := by
    obtain ⟨C₀, hC₀⟩ := hdefect0.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨C₀ / 3, ?_⟩
    filter_upwards [hshift_eq, hμ_small, Metric.ball_mem_nhds (0 : ℝ) hrG_pos, hC₀] with
      h hh_sh hh_μ hh_h hh_d0
    have hGhμ : G h (μloc h) = (2 : ℝ) • μloc h := by
      rw [Prod.ext_iff] at hh_sh
      simp only [duplicatedShift_def] at hh_sh
      dsimp only [G]
      have hsub := congrArg₂ (· - ·) hh_sh.1 hh_sh.2
      rw [sub_self] at hsub
      have hlin : (Ψ h (z₀ + μloc h, z₀ - μloc h)).2 - (Ψ h (z₀ + μloc h, z₀ - μloc h)).1 -
          (2 : ℝ) • μloc h =
          -(((Ψ h (z₀ + μloc h, z₀ - μloc h)).1 + μloc h) -
            ((Ψ h (z₀ + μloc h, z₀ - μloc h)).2 - μloc h)) := by module
      rw [hsub, neg_zero] at hlin
      exact sub_eq_zero.mp hlin
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ G h (t • μloc h) - DG 0 0 (t • μloc h))
      (f' := fun t : ℝ ↦ (DG h (t • μloc h) - DG 0 0) (μloc h))
      (s := Set.uIcc (0 : ℝ) 1) (x := 0) (y := 1)
      (C := 1 * ‖μloc h‖)
      (fun t _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ s • μloc h) (μloc h) t := by
          simpa using (hasDerivAt_id t).smul_const (μloc h)
        have hGh_cd : ContDiff ℝ ∞ (G h) := hG_cd.comp (contDiff_const.prodMk contDiff_id)
        have hd1 : HasDerivAt (fun s : ℝ ↦ G h (s • μloc h)) (DG h (t • μloc h) (μloc h)) t := by
          rw [← hDG_eq h (t • μloc h)]
          exact (((hGh_cd.differentiable (by simp)).differentiableAt).hasFDerivAt).comp_hasDerivAt
            t hline
        have hd2 : HasDerivAt (fun s : ℝ ↦ DG 0 0 (s • μloc h)) (DG 0 0 (μloc h)) t :=
          (DG 0 0).hasFDerivAt.comp_hasDerivAt t hline
        exact (hd1.sub hd2).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hp : dist (h, t • μloc h) (0, 0) < r_G := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by simpa [dist_zero_right] using hh_h, ?_⟩
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hh_μ
        have hdg_le : ‖DG h (t • μloc h) - DG 0 0‖ ≤ 1 := by
          have h0 := hrG_sub hp
          simpa [dist_zero_right] using h0.le
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hdg_le (norm_nonneg _)))
      (convex_uIcc 0 1) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
    simp only [one_smul, zero_smul, map_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
    rw [hGhμ, hDG00] at hmvt
    have h4 : ‖(4 : ℝ) • μloc h - G h 0‖ ≤ ‖μloc h‖ := by
      have heq : (2 : ℝ) • μloc h - ((-2 : ℝ) • ContinuousLinearMap.id ℝ Z) (μloc h) - G h 0 =
          (4 : ℝ) • μloc h - G h 0 := by simp; module
      rwa [heq, one_mul] at hmvt
    have htri : (4 : ℝ) * ‖μloc h‖ - ‖G h 0‖ ≤ ‖μloc h‖ := by
      have h1 : ‖(4 : ℝ) • μloc h‖ - ‖G h 0‖ ≤ ‖(4 : ℝ) • μloc h - G h 0‖ :=
        norm_sub_norm_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1
      linarith
    have hGh0_norm : ‖G h 0‖ ≤ C₀ * ‖h ^ (p + 1)‖ := by
      simpa [G, sub_zero, add_zero] using hh_d0
    linarith
  let DΦ : ℝ → Z → (Z →L[ℝ] Z) := fun h μ ↦
    fderiv ℝ (Function.uncurry Φfst) (h, μ) ∘L ContinuousLinearMap.inr ℝ ℝ Z
  have hDΦ_cd : ContDiff ℝ ∞ (Function.uncurry DΦ) :=
    (((ContinuousLinearMap.compL ℝ Z (ℝ × Z) Z).flip
      (ContinuousLinearMap.inr ℝ ℝ Z)).contDiff).comp
      ((hΦfst_cd.fderiv_right (by simp)).comp (contDiff_fst.prodMk contDiff_snd))
  have hDΦ_eq : ∀ (h : ℝ) (μ : Z), fderiv ℝ (Φfst h) μ = DΦ h μ := fun h μ ↦ by
    have hinr : HasFDerivAt (fun y : Z ↦ (h, y)) (ContinuousLinearMap.inr ℝ ℝ Z) μ := by
      have hp := (hasFDerivAt_const (𝕜 := ℝ) h μ).prodMk (hasFDerivAt_id μ)
      have heq : ContinuousLinearMap.prod (0 : Z →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ Z) =
          ContinuousLinearMap.inr ℝ ℝ Z := by ext v <;> simp
      rwa [heq] at hp
    exact (((hΦfst_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp μ hinr).fderiv
  let M_Φ : ℝ := ‖DΦ 0 0‖ + 1
  have hcont_DΦ : ContinuousAt (fun q : ℝ × Z ↦ ‖DΦ q.1 q.2‖) (0, 0) :=
    continuous_norm.continuousAt.comp hDΦ_cd.continuous.continuousAt
  obtain ⟨r_Φ, hrΦ_pos, hrΦ_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_DΦ.tendsto.eventually (Iio_mem_nhds (lt_add_one ‖DΦ 0 0‖)))
  have hΦ_diff_big : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h ↦ Φfst h (μloc h) - Φfst h 0) (fun h ↦ h ^ (p + 1)) := by
    obtain ⟨C_μ, hC_μ⟩ := hμ_big.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨M_Φ * C_μ, ?_⟩
    have hμ_rΦ : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ‖μloc h‖ < r_Φ := by
      filter_upwards [hμ_tend.eventually (Metric.ball_mem_nhds (0 : Z) hrΦ_pos)] with h hh
      simpa [dist_zero_right] using hh
    filter_upwards [hμ_rΦ, Metric.ball_mem_nhds (0 : ℝ) hrΦ_pos, hC_μ] with h hh_μ hh_h hh_cμ
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := Φfst h) (s := Metric.ball (0 : Z) r_Φ)
      (fun y _ ↦ (((hΦfst_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt))
      (fun y hy ↦ by
        rw [hDΦ_eq h y]
        have hp : dist (h, y) (0, 0) < r_Φ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [dist_zero_right] using hh_h, by simpa [dist_zero_right] using hy⟩
        exact (hrΦ_sub hp).le)
      (convex_ball (0 : Z) r_Φ) (Metric.mem_ball_self hrΦ_pos)
      (by simpa [Metric.mem_ball, dist_zero_right] using hh_μ)
    rw [sub_zero] at hmvt
    calc
      ‖Φfst h (μloc h) - Φfst h 0‖ ≤ M_Φ * ‖μloc h‖ := hmvt
      _ ≤ M_Φ * (C_μ * ‖h ^ (p + 1)‖) :=
          mul_le_mul_of_nonneg_left hh_cμ (by dsimp only [M_Φ]; positivity)
      _ = M_Φ * C_μ * ‖h ^ (p + 1)‖ := by ring
  have hsum_big := (hΦ_diff_big.add hμ_big).add hΨ0_fst_big
  refine hsum_big.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hshift_eq] with h hh_sh
  rw [Prod.ext_iff] at hh_sh
  simp only [duplicatedShift_def] at hh_sh
  have hst : T.stageOut f h z₀ (Yloc (h, z₀)) = Φfst h (μloc h) + μloc h := hh_sh.1.symm
  rw [hst]
  dsimp only [Φfst]
  simp only [add_zero, sub_zero]
  module

/-- **Corollary 5 Part 2 (`extendedrk.tex` line 251)**: monoimplicit symplectic Runge–Kutta
methods of every even order `2 * (m + 1)` (`m : ℕ`) exist—realized explicitly by the reduced
tableau of Ohsawa's symmetric projection applied to the `m`-fold iterated Yoshida composition of
leapfrog steps (`s = 2 * 3 ^ m + 1` stages). -/
theorem exists_monoimplicit_symplectic_arbitrary_order (m : ℕ) :
    ∃ (s : ℕ) (T : ButcherTableau s),
      PaperLib.ButcherTableau.IsMonoimplicit T ∧
      T.IsSymplecticTableau ∧
      ∀ {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
        {f : Z → Z}, ContDiff ℝ ∞ f →
        ∀ z₀ : Z, ∃ Yloc : ℝ × Z → Fin s → Z,
          ContDiffAt ℝ ∞ Yloc (0, z₀) ∧
          Yloc (0, z₀) = (fun _ ↦ z₀) ∧
          (∀ᶠ q in 𝓝 (0, z₀), T.IsStageSolution f q.1 q.2 (Yloc q)) ∧
          ∀ (z : ℝ → Z), (∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ z u) → z 0 = z₀ →
            (∀ᶠ t in 𝓝 (0 : ℝ), deriv z t = f (z t)) →
            Asymptotics.IsBigO (𝓝 (0 : ℝ))
              (fun h ↦ T.stageOut f h z₀ (Yloc (h, z₀)) - z h)
              (fun h ↦ h ^ (2 * (m + 1) + 1)) := by
  let γ := SymmetricComposition.iteratedYoshidaWeights m
  refine ⟨2 * γ.length + 1,
    symmetricProjectionReducedTableau (leapfrogToAlternatingWeights γ),
    symmetricProjectionReducedTableau_isMonoimplicit _,
    symmetricProjectionReducedTableau_isSymplecticTableau _,
    fun {Z} _ _ _ {f} hf z₀ ↦ symmetricProjectionReducedTableau_order_of_composeStep hf
      ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_iteratedYoshidaWeights
        (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
        (duplicatedLeapfrog_neg_self f) m).2.2.2
      z₀⟩

end ArbitraryOrderMethods

end Papers.arxiv_2308_06516
