module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_09243.ThetaSeries

import Mathlib.Analysis.Matrix.PosDef

/-!
# Particular Quadratic Theta Relations on Type $\mathrm{I}$ Hermitian Upper Half-Spaces

This module formalizes Section 2.1 of Nagano (`arXiv:2301.09243`, lines 890–982), deriving explicit
quadratic product identities on Type $\mathrm{I}$ Hermitian upper half-spaces
$\mathbb{H}_{\mathrm{I}}^{(g)}$ directly from lattice reindexing of `hermitianThetaChar`:

1. **Integral-inverse lattice reindexing bridge and quotient parametrization**:
   For $T \in \mathrm{GL}_h(K)$ with $T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$ and
   $T_{\mathbb{C}}^H P T_{\mathbb{C}} = Q$ ($P$ positive-definite Hermitian),
   `thetaGroupG1ProdIntMatEquiv` establishes $\mathfrak{O}_K^{g \times h} \simeq G_1 \times
   \mathfrak{O}_K^{g \times h}$ and `hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1` proves
   $\Theta^Q\begin{bmatrix} A_0 (T^{-1})^H \\ 0 \end{bmatrix}(W) = \sum_{x} \Theta^P\begin{bmatrix}
   A_0 + r(x) \\ 0 \end{bmatrix}(W)$ directly from `hermitianThetaChar_def`.
   `ringOfIntegersQuotDeltaEquiv` establishes $\mathfrak{O}_K / (k \delta \mathfrak{O}_K) \simeq
   \mathrm{ZMod}(k |\delta|^2) \times \mathrm{ZMod}\,k$ for every $k \ge 1$ and positive
   squarefree $d$.
2. **Quadratic theta product formulas**:
   * `hermitianThetaVec_mul_deltaNormSq_left` proves the sharp repaired expansion of
     $\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(|\delta|^2 W)
     \Theta\begin{bmatrix} \alpha_2 \\ 0 \end{bmatrix}(W)$ over
     $(\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \times (\mathbb{Z}/2\mathbb{Z})^g$ for all positive
     squarefree $d$, `hermitianThetaVec_mul_deltaNormSq_left_literal_of_deltaNormSq_eq_one`
     recovers the literal statement when $|\delta|^2 = 1$ ($d \in \{1, 3\}$), and
     `not_hermitianThetaVec_mul_deltaNormSq_left_literal_two` refutes the literal sum at $d = 2$.
   * `hermitianThetaVec_mul_eq_sum` proves Proposition 2.2 expanding
     $\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(W)
     \Theta\begin{bmatrix} \alpha_2 \\ 0 \end{bmatrix}(W)$ over
     $(\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \times (\mathbb{Z}/2\mathbb{Z})^g \times
     (\mathbb{Z}/|\delta|^2\mathbb{Z})^g$ for all positive squarefree $d$.

## Main declarations

* `isIntegral_div_natCast_mul_imagQuadDelta_sub_iff`, `ringOfIntegersQuotDeltaEquiv`
* `thetaGroupG1ProdIntMatEquiv`, `hermitianThetaChar_eq_sum_thetaGroupG1`,
  `hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1`
* `prop01GL`, `prop11GL`, `hermitianThetaVec_mul_deltaNormSq_left`,
  `hermitianThetaVec_mul_deltaNormSq_left_literal_of_deltaNormSq_eq_one`,
  `not_hermitianThetaVec_mul_deltaNormSq_left_literal_two`, `hermitianThetaVec_mul_eq_sum`

## Source correspondence

* Integral-inverse specialization `\label{SumBZ}` (lines 922–930):
  `thetaGroupG1ProdIntMatEquiv`, `hermitianThetaChar_eq_sum_thetaGroupG1`,
  `hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1`.
* Proposition 2.1 (`\label{Prop01}`, lines 897–946): `prop01GL`,
  `hermitianThetaVec_mul_deltaNormSq_left`,
  `hermitianThetaVec_mul_deltaNormSq_left_literal_of_deltaNormSq_eq_one`,
  `not_hermitianThetaVec_mul_deltaNormSq_left_literal_two`.
* Proposition 2.2 (`\label{Prop11}`, lines 956–981): `prop11GL`, `hermitianThetaVec_mul_eq_sum`.

## Formalization Notes

* **Erratum 4 (`\label{Prop01}`, lines 904–910, 938–941)**: In the proof of Proposition 2.1,
  $r = m_1 \delta - m_2$ and $m_2$ are not independent in $\mathfrak{O}_K^g \times
  \mathfrak{O}_K^g$ because $r + m_2 = m_1 \delta \in \delta \mathfrak{O}_K^g$, and
  $|\mathrm{Norm}_{K/\mathbb{Q}}(\det T^{-1})| = 4|\delta|^2$ rather than $4|\delta|^4$. Thus
  the literal sum over $w \in (\mathbb{Z}/|\delta|^2\mathbb{Z})^g$ with $+ u$ holds when
  $|\delta|^2 = 1$ ($d \in \{1, 3\}$,
  `hermitianThetaVec_mul_deltaNormSq_left_literal_of_deltaNormSq_eq_one`), whereas for $d = 2$
  ($|\delta|^2 = 2$) at $g = 1$, $\alpha_1 = \alpha_2 = 0$, $W = i I_1$ the literal RHS exceeds the
  LHS by a strictly positive sum (`not_hermitianThetaVec_mul_deltaNormSq_left_literal_two`).
  Replacing the first characteristic numerator by $\alpha_1 \delta + \alpha_2 - u + v\delta$ and
  summing over $(u, v) \in (\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \times (\mathbb{Z}/2\mathbb{Z})^g$
  yields the exact identity for all positive squarefree $d$
  (`hermitianThetaVec_mul_deltaNormSq_left`).
-/
public section

open Complex Matrix NumberField
open scoped ComplexOrder Matrix QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Integral-Inverse Lattice Reindexing Bridge and Quotient Parametrization -/

section LatticeBridge

private lemma intCast_sub_zmodVal_dvd (n : ℕ) [NeZero n] (a : ℤ) :
    ((n : ℕ) : ℤ) ∣ (((a : ZMod n).val : ℤ) - a) := by
  have h0 : ((((a : ZMod n).val : ℤ) - a : ℤ) : ZMod n) = 0 := by push_cast; simp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

private lemma zmod_eq_of_dvd_sub_val {n : ℕ} [NeZero n] {x y : ZMod n}
    (h : ((n : ℕ) : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ))) : x = y := by
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h

private lemma imagQuadToComplex_delta_mul_star (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d) *
      star (imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d)) =
    ((imagQuadDeltaNormSq d : ℕ) : ℂ) := by
  rw [← imagQuadToComplex_star, ← map_mul, mul_star_coe_imagQuadDelta, map_natCast]

private lemma imagQuadToComplex_delta_ne_zero (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d) ≠ 0 := fun h0 ↦
  coe_imagQuadDelta_ne_zero d hsf (imagQuadToComplex_injective d (by simpa using h0))

private lemma star_coe_imagQuadDelta_ne_zero (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    star (imagQuadDelta d hsf : ImagQuadField d) ≠ 0 := by
  rw [ne_eq, star_eq_zero]; exact coe_imagQuadDelta_ne_zero d hsf

/-- Difference coset divisibility in $\mathfrak{O}_K$: for squarefree $d > 0$ and $m > 0$,
$\frac{u_1 + v_1 \delta}{m \delta} - \frac{u_2 + v_2 \delta}{m \delta}$ is integral over
$\mathbb{Z}$ iff $m |\delta|^2 \mid (u_1 - u_2)$ and $m \mid (v_1 - v_2)$. -/
theorem isIntegral_div_natCast_mul_imagQuadDelta_sub_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {m : ℕ} (hm : 0 < m) (u₁ v₁ u₂ v₂ : ℤ) :
    IsIntegral ℤ
        ((((u₁ : ImagQuadField d) +
              (v₁ : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
            ((m : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d))) -
          (((u₂ : ImagQuadField d) +
              (v₂ : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
            ((m : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)))) ↔
      ((m * imagQuadDeltaNormSq d : ℕ) : ℤ) ∣ (u₁ - u₂) ∧ (m : ℤ) ∣ (v₁ - v₂) := by
  let δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hsub :
      (((u₁ : ImagQuadField d) + (v₁ : ImagQuadField d) * δ) / ((m : ImagQuadField d) * δ)) -
        (((u₂ : ImagQuadField d) + (v₂ : ImagQuadField d) * δ) / ((m : ImagQuadField d) * δ)) =
      ((((u₁ - u₂ : ℤ) : ImagQuadField d) + ((v₁ - v₂ : ℤ) : ImagQuadField d) * δ) /
        ((m : ImagQuadField d) * δ)) := by push_cast; ring
  rw [hsub]
  exact isIntegral_div_natCast_mul_imagQuadDelta_iff hsf hm (u₁ - u₂) (v₁ - v₂)

private lemma mem_span_natCast_mul_imagQuadDelta_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {k : ℕ} (hk : 0 < k) (a b : ℤ) :
    ringOfIntegersCoordEquiv d hsf (a, b) ∈
        Ideal.span {((k : 𝓞 (ImagQuadField d)) * imagQuadDelta d hsf)} ↔
      ((k * imagQuadDeltaNormSq d : ℕ) : ℤ) ∣ a ∧ (k : ℤ) ∣ b := by
  set y : 𝓞 (ImagQuadField d) := (k : 𝓞 (ImagQuadField d)) * imagQuadDelta d hsf
  have hyK : (y : ImagQuadField d) =
      (k : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) := by simp [y]
  have hyK_ne : (y : ImagQuadField d) ≠ 0 := by
    rw [hyK]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (coe_imagQuadDelta_ne_zero d hsf)
  rw [Ideal.mem_span_singleton, ← isIntegral_div_natCast_mul_imagQuadDelta_iff hsf hk a b, ← hyK,
    ← coe_ringOfIntegersCoordEquiv_apply]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hint ↦
    ⟨(⟨_, (mem_integralClosure_iff ℤ (ImagQuadField d)).mpr hint⟩ : 𝓞 (ImagQuadField d)),
      Subtype.ext (mul_div_cancel₀ _ hyK_ne).symm⟩⟩
  · have hcoe : ((ringOfIntegersCoordEquiv d hsf (a, b) : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
        (y : ImagQuadField d) * (w : ImagQuadField d) := by exact_mod_cast hw
    rw [hcoe, mul_div_cancel_left₀ _ hyK_ne]; exact RingOfIntegers.isIntegral_coe w

/-- Quotient parametrization $\mathfrak{O}_K / (k \delta \mathfrak{O}_K) \simeq
\mathrm{ZMod}(k |\delta|^2) \times \mathrm{ZMod}\,k$ for positive squarefree $d$ and $k \ge 1$. -/
noncomputable def ringOfIntegersQuotDeltaEquiv (d : ℕ) [NeZero d] (hsf : Squarefree d)
    (k : ℕ) [NeZero k] :
    (ZMod (k * imagQuadDeltaNormSq d) × ZMod k) ≃
      (𝓞 (ImagQuadField d) ⧸ Ideal.span {((k : 𝓞 (ImagQuadField d)) * imagQuadDelta d hsf)}) := by
  let I := Ideal.span {((k : 𝓞 (ImagQuadField d)) * imagQuadDelta d hsf)}
  have hk : 0 < k := NeZero.pos k
  refine Equiv.ofBijective
    (fun p : ZMod (k * imagQuadDeltaNormSq d) × ZMod k ↦
      Ideal.Quotient.mk I (ringOfIntegersCoordEquiv d hsf ((p.1.val : ℤ), (p.2.val : ℤ))))
    ⟨fun p₁ p₂ h ↦ ?_, fun q ↦ ?_⟩
  · rw [Ideal.Quotient.eq, ← map_sub, Prod.mk_sub_mk,
      mem_span_natCast_mul_imagQuadDelta_iff hsf hk] at h
    exact Prod.ext (zmod_eq_of_dvd_sub_val h.1) (zmod_eq_of_dvd_sub_val h.2)
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨a, b⟩, hab⟩ := (ringOfIntegersCoordEquiv d hsf).surjective z
    refine ⟨((a : ZMod (k * imagQuadDeltaNormSq d)), (b : ZMod k)), ?_⟩
    rw [Ideal.Quotient.eq, ← hab, ← map_sub, Prod.mk_sub_mk,
      mem_span_natCast_mul_imagQuadDelta_iff hsf hk]
    exact ⟨intCast_sub_zmodVal_dvd _ a, intCast_sub_zmodVal_dvd _ b⟩

private lemma posDef_of_conjTranspose_mul_mul_eq {d h : ℕ}
    (T : GL (Fin h) (ImagQuadField d)) {P Q : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (hQ : (mapImagQuadComplex d T.val)ᴴ * P * mapImagQuadComplex d T.val = Q) : Q.PosDef := by
  have hmul : mapImagQuadComplex d T⁻¹.val * mapImagQuadComplex d T.val = 1 := by
    rw [mapImagQuadComplex_mul, Units.inv_mul]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [← hQ]
  refine hP.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg (mapImagQuadComplex d T⁻¹.val).mulVec hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h

private noncomputable def thetaGroupG1Map (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) :
    Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) → thetaGroupG1 d g h T := fun N ↦
  thetaGroupG1Mk d g h T ⟨(intMatAddEquiv d g h N).1 * (T.val)ᴴ,
    mem_rightMulIntMatAddSubgroup_iff.mpr ⟨(intMatAddEquiv d g h N).1,
      (intMatAddEquiv d g h N).2, rfl⟩⟩

private lemma thetaGroupG1Map_surjective (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) : Function.Surjective (thetaGroupG1Map d g h T) := by
  intro γ
  obtain ⟨x, rfl⟩ := thetaGroupG1Mk_surjective d g h T γ
  obtain ⟨N₀, hN₀, hN₀T⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x.2
  refine ⟨(intMatAddEquiv d g h).symm ⟨N₀, hN₀⟩, congrArg (thetaGroupG1Mk d g h T) (Subtype.ext ?_)⟩
  change ((intMatAddEquiv d g h ((intMatAddEquiv d g h).symm ⟨N₀, hN₀⟩)).1 * (T.val)ᴴ) = x.1
  rw [AddEquiv.apply_symm_apply]; exact hN₀T

private noncomputable def thetaGroupG1Section (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) :
    thetaGroupG1 d g h T → Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) :=
  Function.surjInv (thetaGroupG1Map_surjective d g h T)

/-- Chosen representative in $\mathrm{Mat}(g, h; \mathfrak{O}_K) T^H$ for each coset in
`thetaGroupG1 d g h T`. -/
noncomputable def thetaGroupG1Rep (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (γ : thetaGroupG1 d g h T) :
    Matrix (Fin g) (Fin h) (ImagQuadField d) :=
  (intMatAddEquiv d g h (thetaGroupG1Section d g h T γ)).1 * (T.val)ᴴ

theorem thetaGroupG1Rep_mem (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d))
    (γ : thetaGroupG1 d g h T) :
    thetaGroupG1Rep d g h T γ ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ :=
  mem_rightMulIntMatAddSubgroup_iff.mpr
    ⟨(intMatAddEquiv d g h (thetaGroupG1Section d g h T γ)).1,
      (intMatAddEquiv d g h (thetaGroupG1Section d g h T γ)).2, rfl⟩

@[simp] theorem thetaGroupG1Mk_thetaGroupG1Rep (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (γ : thetaGroupG1 d g h T) :
    thetaGroupG1Mk d g h T ⟨thetaGroupG1Rep d g h T γ, thetaGroupG1Rep_mem d g h T γ⟩ = γ :=
  Function.surjInv_eq (thetaGroupG1Map_surjective d g h T) γ

/-- **Integral-inverse lattice bijection** $\mathrm{Mat}(g, h; \mathfrak{O}_K) \simeq G_1 \times
\mathrm{Mat}(g, h; \mathfrak{O}_K)$ when $T \in \mathrm{GL}_h(K)$ satisfies
$T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$. -/
noncomputable def thetaGroupG1ProdIntMatEquiv (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (hT_inv : T⁻¹.val ∈ intMatAddSubgroup d h h) :
    (thetaGroupG1 d g h T × Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) ≃
      Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) := by
  have hT_invH : (T⁻¹.val)ᴴ ∈ intMatAddSubgroup d h h :=
    conjTranspose_mem_intMatAddSubgroup_iff.mpr hT_inv
  have hmul1 : (T⁻¹.val)ᴴ * (T.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  have hmul2 : (T.val)ᴴ * (T⁻¹.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  refine
    { toFun := fun p ↦
        thetaGroupG1Section d g h T p.1 +
          (intMatAddEquiv d g h).symm
            ⟨(intMatAddEquiv d g h p.2).1 * (T⁻¹.val)ᴴ,
              mul_mem_intMatAddSubgroup (intMatAddEquiv d g h p.2).2 hT_invH⟩
      invFun := fun N ↦
        let γ := thetaGroupG1Map d g h T N
        have hdiff : ((intMatAddEquiv d g h N).1 -
            (intMatAddEquiv d g h (thetaGroupG1Section d g h T γ)).1) * (T.val)ᴴ ∈
            intMatAddSubgroup d g h := by
          rw [Matrix.sub_mul]
          exact (thetaGroupG1Mk_eq_iff T ⟨(intMatAddEquiv d g h N).1 * (T.val)ᴴ, _⟩
            ⟨thetaGroupG1Rep d g h T γ, thetaGroupG1Rep_mem d g h T γ⟩).mp
            (by rw [thetaGroupG1Mk_thetaGroupG1Rep]; rfl)
        (γ, (intMatAddEquiv d g h).symm ⟨_, hdiff⟩)
      left_inv := fun ⟨γ, M⟩ ↦ by
        dsimp only
        set N := thetaGroupG1Section d g h T γ +
          (intMatAddEquiv d g h).symm
            ⟨(intMatAddEquiv d g h M).1 * (T⁻¹.val)ᴴ,
              mul_mem_intMatAddSubgroup (intMatAddEquiv d g h M).2 hT_invH⟩
        have hN_mul : (intMatAddEquiv d g h N).1 * (T.val)ᴴ =
            thetaGroupG1Rep d g h T γ + (intMatAddEquiv d g h M).1 := by
          simp only [N, map_add, AddSubgroup.coe_add, AddEquiv.apply_symm_apply, Matrix.add_mul,
            Matrix.mul_assoc, hmul1, Matrix.mul_one, thetaGroupG1Rep]
        have hγ : thetaGroupG1Map d g h T N = γ := by
          have hsub : (intMatAddEquiv d g h N).1 * (T.val)ᴴ - thetaGroupG1Rep d g h T γ ∈
              intMatAddSubgroup d g h := by
            rw [hN_mul, add_sub_cancel_left]
            exact (intMatAddEquiv d g h M).2
          have heq : thetaGroupG1Map d g h T N =
              thetaGroupG1Mk d g h T
                ⟨thetaGroupG1Rep d g h T γ, thetaGroupG1Rep_mem d g h T γ⟩ :=
            (thetaGroupG1Mk_eq_iff T _ _).mpr hsub
          rwa [thetaGroupG1Mk_thetaGroupG1Rep] at heq
        refine Prod.ext hγ ?_
        apply (intMatAddEquiv d g h).injective; apply Subtype.ext
        rw [AddEquiv.apply_symm_apply]; dsimp only
        rw [hγ, Matrix.sub_mul, hN_mul]; exact add_sub_cancel_left _ _
      right_inv := fun N ↦ by
        dsimp only
        apply (intMatAddEquiv d g h).injective; apply Subtype.ext
        simp only [map_add, AddSubgroup.coe_add, AddEquiv.apply_symm_apply, Matrix.mul_assoc,
          hmul2, Matrix.mul_one, add_sub_cancel] }

private lemma coe_thetaGroupG1ProdIntMatEquiv_apply (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (hT_inv : T⁻¹.val ∈ intMatAddSubgroup d h h)
    (γ : thetaGroupG1 d g h T) (M : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    (thetaGroupG1ProdIntMatEquiv d g h T hT_inv (γ, M)).map
        (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) =
      (M.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
        thetaGroupG1Rep d g h T γ) * (T⁻¹.val)ᴴ := by
  have hmul : (T.val)ᴴ * (T⁻¹.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  rw [← coe_intMatAddEquiv_apply]
  change (intMatAddEquiv d g h (thetaGroupG1ProdIntMatEquiv d g h T hT_inv (γ, M))).1 = _
  simp only [thetaGroupG1ProdIntMatEquiv, Equiv.coe_fn_mk, map_add, AddSubgroup.coe_add,
    AddEquiv.apply_symm_apply, thetaGroupG1Rep, Matrix.add_mul, Matrix.mul_assoc, hmul,
    Matrix.mul_one, coe_intMatAddEquiv_apply]
  abel

/-- **Integral-inverse theta reindexing identity**: when $T \in \mathrm{GL}_h(K)$ has
$T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$ and $T_{\mathbb{C}}^H P T_{\mathbb{C}} = Q$
($P$ positive-definite Hermitian),
$\Theta^Q\begin{bmatrix} A_0 (T^{-1})^H \\ 0 \end{bmatrix}(W) = \sum_{\gamma \in G_1}
\Theta^P\begin{bmatrix} A_0 + \mathrm{rep}(\gamma) \\ 0 \end{bmatrix}(W)$. -/
theorem hermitianThetaChar_eq_sum_thetaGroupG1 (d : ℕ) [NeZero d] {g h : ℕ}
    (T : GL (Fin h) (ImagQuadField d)) (hT_inv : T⁻¹.val ∈ intMatAddSubgroup d h h)
    {P Q : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (hQ : (mapImagQuadComplex d T.val)ᴴ * P * mapImagQuadComplex d T.val = Q)
    (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d Q (A₀ * (T⁻¹.val)ᴴ) 0 W =
      ∑' γ : thetaGroupG1 d g h T,
        hermitianThetaChar d P (A₀ + thetaGroupG1Rep d g h T γ) 0 W := by
  have hQ_pos : Q.PosDef := posDef_of_conjTranspose_mul_mul_eq T hP hQ
  have hsum : Summable (hermitianThetaCharTerm d Q (A₀ * (T⁻¹.val)ᴴ) 0 W ∘
      thetaGroupG1ProdIntMatEquiv d g h T hT_inv) :=
    (thetaGroupG1ProdIntMatEquiv d g h T hT_inv).summable_iff.mpr
      (summable_hermitianThetaCharTerm d hQ_pos (A₀ * (T⁻¹.val)ᴴ) 0 hW)
  have hterm : ∀ (γ : thetaGroupG1 d g h T) (M : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))),
      hermitianThetaCharTerm d Q (A₀ * (T⁻¹.val)ᴴ) 0 W
          (thetaGroupG1ProdIntMatEquiv d g h T hT_inv (γ, M)) =
        hermitianThetaCharTerm d P (A₀ + thetaGroupG1Rep d g h T γ) 0 W M := by
    intro γ M
    rw [hermitianThetaCharTerm_def, hermitianThetaCharTerm_def]; dsimp only
    have hB0 : mapImagQuadComplex d (0 : Matrix (Fin g) (Fin h) (ImagQuadField d)) = 0 :=
      Matrix.ext fun _ _ ↦ by simp
    simp only [hB0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Complex.ofReal_zero,
      mul_zero, add_zero]
    congr 2
    set X_P : Matrix (Fin g) (Fin h) ℂ :=
      mapImagQuadComplex d (M.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
        (A₀ + thetaGroupG1Rep d g h T γ))
    set Tℂ : Matrix (Fin h) (Fin h) ℂ := mapImagQuadComplex d T.val
    set Tinvℂ : Matrix (Fin h) (Fin h) ℂ := mapImagQuadComplex d T⁻¹.val
    have hTTinv : Tℂ * Tinvℂ = 1 := by
      rw [mapImagQuadComplex_mul, Units.mul_inv]
      exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hXQ : mapImagQuadComplex d
        ((thetaGroupG1ProdIntMatEquiv d g h T hT_inv (γ, M)).map
            (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
          A₀ * (T⁻¹.val)ᴴ) = X_P * Tinvℂᴴ := by
      rw [coe_thetaGroupG1ProdIntMatEquiv_apply d g h T hT_inv γ M, ← Matrix.add_mul,
        ← mapImagQuadComplex_mul d]
      dsimp only [Tinvℂ]
      rw [← mapImagQuadComplex_conjTranspose]
      have harg : M.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
          thetaGroupG1Rep d g h T γ + A₀ =
          M.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
            (A₀ + thetaGroupG1Rep d g h T γ) := by abel
      rw [harg]
    rw [hXQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hQ]
    calc Matrix.trace ((Tinvℂ * X_Pᴴ) * W * (X_P * Tinvℂᴴ) * (Tℂᴴ * P * Tℂ))
        = Matrix.trace (Tinvℂ * (X_Pᴴ * W * X_P * ((Tinvℂᴴ * Tℂᴴ) * P) * Tℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Tinvℂ * (X_Pᴴ * W * X_P * P * Tℂ)) := by
          rw [← Matrix.conjTranspose_mul, hTTinv, Matrix.conjTranspose_one, Matrix.one_mul]
      _ = Matrix.trace (X_Pᴴ * W * X_P * P * (Tℂ * Tinvℂ)) := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = Matrix.trace (X_Pᴴ * W * X_P * P) := by rw [hTTinv, Matrix.mul_one]
  have hsum' : Summable fun p : thetaGroupG1 d g h T ×
      Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) ↦
      hermitianThetaCharTerm d P (A₀ + thetaGroupG1Rep d g h T p.1) 0 W p.2 :=
    hsum.congr fun p ↦ hterm p.1 p.2
  rw [hermitianThetaChar_def, ← (thetaGroupG1ProdIntMatEquiv d g h T hT_inv).tsum_eq]
  refine (tsum_congr fun p : thetaGroupG1 d g h T ×
      Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) ↦ hterm p.1 p.2).trans ?_
  rw [hsum'.tsum_prod'
    (fun γ ↦ summable_hermitianThetaCharTerm d hP (A₀ + thetaGroupG1Rep d g h T γ) 0 hW)]
  simp only [hermitianThetaChar_def]

/-- **Parametrized integral-inverse theta reindexing**: given any finite index type $\iota$ and
coset representatives $r : \iota \to \mathrm{Mat}(g, h; \mathfrak{O}_K) T^H$ mapping bijectively
onto $G_1$, $\Theta^Q\begin{bmatrix} A_0 (T^{-1})^H \\ 0 \end{bmatrix}(W) = \sum_{x : \iota}
\Theta^P\begin{bmatrix} A_0 + r(x) \\ 0 \end{bmatrix}(W)$. -/
theorem hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1 (d : ℕ) [NeZero d] {g h : ℕ}
    (T : GL (Fin h) (ImagQuadField d)) (hT_inv : T⁻¹.val ∈ intMatAddSubgroup d h h)
    {P Q : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (hQ : (mapImagQuadComplex d T.val)ᴴ * P * mapImagQuadComplex d T.val = Q)
    (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf)
    {ι : Type*} [Fintype ι]
    (r : ι → Matrix (Fin g) (Fin h) (ImagQuadField d))
    (hr_mem : ∀ x, r x ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ)
    (hr_bij : Function.Bijective (fun x ↦ thetaGroupG1Mk d g h T ⟨r x, hr_mem x⟩)) :
    hermitianThetaChar d Q (A₀ * (T⁻¹.val)ᴴ) 0 W =
      ∑ x : ι, hermitianThetaChar d P (A₀ + r x) 0 W := by
  let _ : Fintype (thetaGroupG1 d g h T) := Fintype.ofFinite _
  let e : ι ≃ thetaGroupG1 d g h T := Equiv.ofBijective _ hr_bij
  rw [hermitianThetaChar_eq_sum_thetaGroupG1 d T hT_inv hP hQ A₀ hW, tsum_fintype, ← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdiff : (A₀ + thetaGroupG1Rep d g h T (e x)) - (A₀ + r x) ∈ intMatAddSubgroup d g h := by
    have hsub : (A₀ + thetaGroupG1Rep d g h T (e x)) - (A₀ + r x) =
        thetaGroupG1Rep d g h T (e x) - r x := by abel
    rw [hsub, ← thetaGroupG1Mk_eq_iff T
      ⟨thetaGroupG1Rep d g h T (e x), thetaGroupG1Rep_mem d g h T (e x)⟩ ⟨r x, hr_mem x⟩,
      thetaGroupG1Mk_thetaGroupG1Rep]
    rfl
  exact hermitianThetaChar_congr_intMat d P 0 hdiff W

end LatticeBridge

/-! ### 2. Quadratic Product Relations (`\label{Prop01}` and `\label{Prop11}`) -/

section QuadraticRelations

private noncomputable def prop01Mat (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    Matrix (Fin 2) (Fin 2) (ImagQuadField d) :=
  let δbar : ImagQuadField d := star (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦
    if j = 0 then (2 : ImagQuadField d)⁻¹
    else if i = 0 then (2 * δbar)⁻¹ else -(2 * δbar)⁻¹

private noncomputable def prop01InvMat (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    Matrix (Fin 2) (Fin 2) (ImagQuadField d) :=
  let δbar : ImagQuadField d := star (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then δbar else -δbar

private lemma prop01Mat_mul_inv (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    prop01Mat d hsf * prop01InvMat d hsf = 1 := by
  have hδbar := star_coe_imagQuadDelta_ne_zero d hsf
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [prop01Mat, prop01InvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.one_apply]
  all_goals (field_simp [hδbar]; ring)

private lemma prop01InvMat_mul (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    prop01InvMat d hsf * prop01Mat d hsf = 1 := by
  have hδbar := star_coe_imagQuadDelta_ne_zero d hsf
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [prop01Mat, prop01InvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.one_apply]
  all_goals (field_simp [hδbar]; ring)

/-- Invertible $2 \times 2$ transformation $T = \frac{1}{2\overline{\delta}}
\begin{pmatrix} \overline{\delta} & 1 \\ \overline{\delta} & -1 \end{pmatrix} \in
\mathrm{GL}_2(K)$ for Proposition 2.1. -/
noncomputable def prop01GL (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    GL (Fin 2) (ImagQuadField d) :=
  ⟨prop01Mat d hsf, prop01InvMat d hsf, prop01Mat_mul_inv d hsf, prop01InvMat_mul d hsf⟩

private lemma prop01GL_inv_mem_intMat (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (prop01GL d hsf)⁻¹.val ∈ intMatAddSubgroup d 2 2 := by
  rw [mem_intMatAddSubgroup_iff]; intro i j
  change IsIntegral ℤ (prop01InvMat d hsf i j)
  fin_cases i <;> fin_cases j <;>
    simp [prop01InvMat, isIntegral_one, isIntegral_star_imagQuadDelta d hsf]

private lemma prop01GL_conjTranspose_mul_mul (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ : Fin 2 ↦ (((2 * imagQuadDeltaNormSq d : ℕ) : ℚ) : ℂ)
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun j : Fin 2 ↦
        (((if j = 0 then imagQuadDeltaNormSq d else 1 : ℕ) : ℚ) : ℂ)
    (mapImagQuadComplex d (prop01GL d hsf).val)ᴴ * P *
      mapImagQuadComplex d (prop01GL d hsf).val = Q := by
  dsimp only
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  set δℂ : ℂ := imagQuadToComplex d δ
  have hδℂ : δℂ ≠ 0 := imagQuadToComplex_delta_ne_zero d hsf
  have hstar_δℂ : star δℂ ≠ 0 := by rwa [ne_eq, star_eq_zero]
  have hnorm : δℂ * star δℂ = ((imagQuadDeltaNormSq d : ℕ) : ℂ) :=
    imagQuadToComplex_delta_mul_star d hsf
  dsimp only [δℂ, δ] at hδℂ hstar_δℂ hnorm ⊢
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop01GL, prop01Mat, Matrix.of_apply,
      Fin.zero_eta, zero_ne_one, one_ne_zero, ↓reduceIte, map_inv₀, map_ofNat, star_inv₀,
      star_ofNat, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero, zero_add]
    push_cast; field_simp; ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop01GL, prop01Mat, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, map_inv₀,
      map_mul, map_neg, map_ofNat, imagQuadToComplex_star, star_inv₀, star_ofNat,
      Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero, zero_add]
    field_simp [hδℂ, hstar_δℂ]; ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop01GL, prop01Mat, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, map_inv₀,
      map_mul, map_neg, map_ofNat, imagQuadToComplex_star, star_inv₀, star_mul', star_neg,
      star_ofNat, star_star, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero,
      zero_add]
    field_simp [hδℂ, hstar_δℂ]; ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop01GL, prop01Mat, Matrix.of_apply,
      Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, map_inv₀,
      map_mul, map_neg, map_ofNat, imagQuadToComplex_star, star_inv₀, star_mul', star_neg,
      star_ofNat, star_star, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero,
      zero_add, Nat.cast_one]
    push_cast; rw [← hnorm]; field_simp [hδℂ, hstar_δℂ]; ring

private noncomputable def prop01Rep (d : ℕ) [NeZero d] (hsf : Squarefree d) {g : ℕ}
    (u : Fin g → ZMod (2 * imagQuadDeltaNormSq d)) (v : Fin g → ZMod 2) :
    Matrix (Fin g) (Fin 2) (ImagQuadField d) :=
  let δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦
    if j = 0 then
      (-((u i).val : ImagQuadField d) + ((v i).val : ImagQuadField d) * δ) / (2 * δ)
    else
      (((u i).val : ImagQuadField d) + ((v i).val : ImagQuadField d) * δ) / (2 * δ)

private lemma prop01Rep_mem (d : ℕ) [NeZero d] (hsf : Squarefree d) {g : ℕ}
    (u : Fin g → ZMod (2 * imagQuadDeltaNormSq d)) (v : Fin g → ZMod 2) :
    prop01Rep d hsf u v ∈ rightMulIntMatAddSubgroup d g 2 ((prop01GL d hsf).val)ᴴ := by
  rw [mem_rightMulIntMatAddSubgroup_conjTranspose_iff, mem_intMatAddSubgroup_iff]
  have hδ := coe_imagQuadDelta_ne_zero d hsf
  intro i j
  rcases j with ⟨_ | _ | j, hj⟩
  · change IsIntegral ℤ ((prop01Rep d hsf u v * (prop01InvMat d hsf)ᴴ) i 0)
    have hentry : (prop01Rep d hsf u v * (prop01InvMat d hsf)ᴴ) i 0 =
        (((v i).val : ℤ) : ImagQuadField d) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, prop01Rep,
        prop01InvMat, Matrix.of_apply, one_ne_zero, ↓reduceIte, star_one, mul_one]
      push_cast; field_simp [hδ]; ring
    rw [hentry]; exact isIntegral_intCast _
  · change IsIntegral ℤ ((prop01Rep d hsf u v * (prop01InvMat d hsf)ᴴ) i 1)
    have hentry : (prop01Rep d hsf u v * (prop01InvMat d hsf)ᴴ) i 1 =
        (-(((u i).val : ℤ) : ImagQuadField d)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, prop01Rep,
        prop01InvMat, Matrix.of_apply, one_ne_zero, ↓reduceIte, star_neg, star_star]
      push_cast; field_simp [hδ]; ring
    rw [hentry]; exact (isIntegral_intCast _).neg
  · omega

private lemma prop01Rep_bijective (d : ℕ) [NeZero d] (hsf : Squarefree d) (g : ℕ) :
    Function.Bijective fun p : (Fin g → ZMod (2 * imagQuadDeltaNormSq d)) × (Fin g → ZMod 2) ↦
      thetaGroupG1Mk d g 2 (prop01GL d hsf)
        ⟨prop01Rep d hsf p.1 p.2, prop01Rep_mem d hsf p.1 p.2⟩ := by
  set N : ℕ := imagQuadDeltaNormSq d
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hδ : δ ≠ 0 := coe_imagQuadDelta_ne_zero d hsf
  constructor
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    rw [thetaGroupG1Mk_eq_iff, mem_intMatAddSubgroup_iff] at h
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    · have hi1 := h i 1
      simp only [Matrix.sub_apply, prop01Rep, Matrix.of_apply, one_ne_zero, ↓reduceIte] at hi1
      have hdvd := (isIntegral_div_natCast_mul_imagQuadDelta_sub_iff hsf zero_lt_two
        ((u₁ i).val : ℤ) ((v₁ i).val : ℤ) ((u₂ i).val : ℤ) ((v₂ i).val : ℤ)).mp
        (by simpa [δ] using hi1)
      first | exact zmod_eq_of_dvd_sub_val hdvd.1 | exact zmod_eq_of_dvd_sub_val hdvd.2
  · intro γ
    obtain ⟨x, rfl⟩ := thetaGroupG1Mk_surjective d g 2 (prop01GL d hsf) γ
    obtain ⟨M, hM, hMT⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x.2
    rw [mem_intMatAddSubgroup_iff] at hM
    choose a₀ b₀ hM₀ using fun i ↦
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf _).mp (hM i 0)
    choose a₁ b₁ hM₁ using fun i ↦
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf _).mp (hM i 1)
    let t : ℤ := if (-(d : ℤ)) % 4 = 1 then 1 else 0
    have hδsq : δ ^ 2 = (t : ImagQuadField d) * δ - (N : ImagQuadField d) := by
      by_cases hd4 : (-(d : ℤ)) % 4 = 1
      · simp [t, hd4, δ, N, sq_coe_imagQuadDelta_of_mod_four_eq_one hsf hd4]
      · simp [t, hd4, δ, N, sq_coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]
    dsimp only [δ, N] at hδsq
    let U (i : Fin g) : ℤ := -(a₁ i) - b₀ i * (N : ℤ)
    let V (i : Fin g) : ℤ := a₀ i + b₀ i * t - b₁ i
    let u : Fin g → ZMod (2 * N) := fun i ↦ (U i : ZMod (2 * N))
    let v : Fin g → ZMod 2 := fun i ↦ (V i : ZMod 2)
    refine ⟨(u, v), ?_⟩
    rw [thetaGroupG1Mk_eq_iff, ← hMT, mem_intMatAddSubgroup_iff]
    intro i j
    rcases j with ⟨_ | _ | j, hj⟩
    · change IsIntegral ℤ ((prop01Rep d hsf u v - M * ((prop01GL d hsf).val)ᴴ) i 0)
      have hentry : (prop01Rep d hsf u v - M * ((prop01GL d hsf).val)ᴴ) i 0 =
          (((-((u i).val : ℤ) - a₁ i + b₀ i * (N : ℤ) : ℤ) : ImagQuadField d) +
            ((((v i).val : ℤ) - (a₀ i + b₀ i * t + b₁ i) : ℤ) : ImagQuadField d) * δ) /
            (2 * δ) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          prop01Rep, prop01GL, prop01Mat, Matrix.of_apply, one_ne_zero, ↓reduceIte, hM₀, hM₁,
          star_inv₀, star_ofNat, star_mul', star_star]
        dsimp only [δ] at hδ ⊢
        push_cast; field_simp [hδ]; linear_combination -(b₀ i : ImagQuadField d) * hδsq
      rw [hentry]; dsimp only [δ]
      rw [← Nat.cast_two (R := ImagQuadField d),
        isIntegral_div_natCast_mul_imagQuadDelta_iff hsf zero_lt_two]
      obtain ⟨qu, hqu⟩ := intCast_sub_zmodVal_dvd (2 * N) (U i)
      obtain ⟨qv, hqv⟩ := intCast_sub_zmodVal_dvd 2 (V i)
      exact ⟨⟨-qu + b₀ i, by dsimp only [u, U, N] at hqu ⊢; push_cast at hqu ⊢; linarith⟩,
        ⟨qv - b₁ i, by dsimp only [v, V] at hqv ⊢; push_cast at hqv ⊢; linarith⟩⟩
    · change IsIntegral ℤ ((prop01Rep d hsf u v - M * ((prop01GL d hsf).val)ᴴ) i 1)
      have hentry : (prop01Rep d hsf u v - M * ((prop01GL d hsf).val)ᴴ) i 1 =
          (((((u i).val : ℤ) - U i : ℤ) : ImagQuadField d) +
            ((((v i).val : ℤ) - V i : ℤ) : ImagQuadField d) * δ) / (2 * δ) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          prop01Rep, prop01GL, prop01Mat, Matrix.of_apply, one_ne_zero, ↓reduceIte, hM₀, hM₁,
          star_inv₀, star_ofNat, star_mul', star_neg, star_star]
        dsimp only [δ, U, V] at hδ ⊢
        push_cast; field_simp [hδ]; linear_combination -(b₀ i : ImagQuadField d) * hδsq
      rw [hentry]; dsimp only [δ]
      rw [← Nat.cast_two (R := ImagQuadField d),
        isIntegral_div_natCast_mul_imagQuadDelta_iff hsf zero_lt_two]
      exact ⟨intCast_sub_zmodVal_dvd (2 * N) (U i),
        by exact_mod_cast intCast_sub_zmodVal_dvd 2 (V i)⟩
    · omega

/-- **Proposition 2.1 (`\label{Prop01}`, sharp repaired identity)**: for positive squarefree $d$,
$g \in \mathbb{N}$, $\alpha_1, \alpha_2 \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(|\delta|^2 W) \cdot
\Theta\begin{bmatrix} \alpha_2 \\ 0 \end{bmatrix}(W) =
\sum_{\substack{u \in (\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \\ v \in (\mathbb{Z}/2\mathbb{Z})^g}}
\Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 \delta + \alpha_2 - u + v\delta) \\ 0
\end{bmatrix}(2|\delta|^2 W) \cdot
\Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 \delta - \alpha_2 + u + v\delta) \\ 0
\end{bmatrix}(2|\delta|^2 W).$$ -/
theorem hermitianThetaVec_mul_deltaNormSq_left (d : ℕ) [NeZero d] (hsf : Squarefree d)
    {g : ℕ} (α₁ α₂ : Fin g → ImagQuadField d)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaVec d α₁ 0 (((imagQuadDeltaNormSq d : ℕ) : ℂ) • W) *
      hermitianThetaVec d α₂ 0 W =
    ∑ u : Fin g → ZMod (2 * imagQuadDeltaNormSq d),
      ∑ v : Fin g → ZMod 2,
        hermitianThetaVec d
            (fun i ↦ (α₁ i * (imagQuadDelta d hsf : ImagQuadField d) + α₂ i -
              ((u i).val : ImagQuadField d) +
              ((v i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
              (2 * (imagQuadDelta d hsf : ImagQuadField d)))
            0 (((2 * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) *
          hermitianThetaVec d
            (fun i ↦ (α₁ i * (imagQuadDelta d hsf : ImagQuadField d) - α₂ i +
              ((u i).val : ImagQuadField d) +
              ((v i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
              (2 * (imagQuadDelta d hsf : ImagQuadField d)))
            0 (((2 * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) := by
  set N : ℕ := imagQuadDeltaNormSq d
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hδ : δ ≠ 0 := coe_imagQuadDelta_ne_zero d hsf
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun _ : Fin 2 ↦ (((2 * N : ℕ) : ℚ) : ℂ)
  have hP : P.PosDef := Matrix.PosDef.diagonal fun _ ↦
    RCLike.ofReal_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (imagQuadDeltaNormSq_pos d)))
  let A₀ : Matrix (Fin g) (Fin 2) (ImagQuadField d) :=
    Matrix.of fun i j ↦
      if j = 0 then (α₁ i * δ + α₂ i) / (2 * δ) else (α₁ i * δ - α₂ i) / (2 * δ)
  have hA₀_mul : A₀ * ((prop01GL d hsf)⁻¹.val)ᴴ =
      Matrix.of fun (i : Fin g) (j : Fin 2) ↦ if j = 0 then α₁ i else α₂ i := by
    have hinv : (prop01GL d hsf)⁻¹.val = prop01InvMat d hsf := rfl
    rw [hinv]
    apply Matrix.ext; intro i j
    fin_cases j
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, A₀, prop01InvMat]
      field_simp [hδ]; ring
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, A₀, prop01InvMat]
      field_simp [hδ]; ring
  have hbridge := hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1 d (prop01GL d hsf)
    (prop01GL_inv_mem_intMat d hsf) hP (prop01GL_conjTranspose_mul_mul d hsf) A₀ hW
    (fun p : (Fin g → ZMod (2 * N)) × (Fin g → ZMod 2) ↦ prop01Rep d hsf p.1 p.2)
    (fun p ↦ prop01Rep_mem d hsf p.1 p.2) (prop01Rep_bijective d hsf g)
  rw [hA₀_mul, hermitianThetaChar_diagonal_rat d
    (α := fun j : Fin 2 ↦ ((if j = 0 then N else 1 : ℕ) : ℚ))
    (fun j ↦ Nat.cast_pos.mpr (by fin_cases j <;> simp [N, imagQuadDeltaNormSq_pos d])) _ 0 hW,
    Fin.prod_univ_two] at hbridge
  simp only [Matrix.of_apply, Matrix.zero_apply, one_ne_zero, ↓reduceIte, Nat.cast_one,
    Rat.cast_one, one_smul, Rat.cast_natCast] at hbridge
  change hermitianThetaVec d α₁ 0 (((imagQuadDeltaNormSq d : ℕ) : ℂ) • W) *
    hermitianThetaVec d α₂ 0 W = _ at hbridge
  rw [hbridge, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hermitianThetaChar_diagonal_rat d
    (α := fun _ : Fin 2 ↦ ((2 * N : ℕ) : ℚ))
    (fun _ ↦ Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (imagQuadDeltaNormSq_pos d))) _ 0 hW,
    Fin.prod_univ_two]
  simp only [Matrix.add_apply, A₀, prop01Rep, Matrix.of_apply,
    one_ne_zero, ↓reduceIte, Rat.cast_natCast]
  congr 1 <;> congr 1 <;> funext i <;> ring

/-- When $|\delta|^2 = 1$ ($d \in \{1, 3\}$), the literal sum in Proposition 2.1
over $u, v, w$ holds identically. -/
theorem hermitianThetaVec_mul_deltaNormSq_left_literal_of_deltaNormSq_eq_one (d : ℕ) [NeZero d]
    (hsf : Squarefree d) (hN1 : imagQuadDeltaNormSq d = 1)
    {g : ℕ} (α₁ α₂ : Fin g → ImagQuadField d)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaVec d α₁ 0 (((imagQuadDeltaNormSq d : ℕ) : ℂ) • W) *
      hermitianThetaVec d α₂ 0 W =
    ∑ u : Fin g → ZMod (2 * imagQuadDeltaNormSq d),
      ∑ v : Fin g → ZMod 2,
        ∑ w : Fin g → ZMod (imagQuadDeltaNormSq d),
          hermitianThetaVec d
              (fun i ↦ (α₁ i * (imagQuadDelta d hsf : ImagQuadField d) + α₂ i +
                ((u i).val : ImagQuadField d) +
                ((v i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) +
                2 * ((w i).val : ImagQuadField d)) /
                (2 * (imagQuadDelta d hsf : ImagQuadField d)))
              0 (((2 * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) *
            hermitianThetaVec d
              (fun i ↦ (α₁ i * (imagQuadDelta d hsf : ImagQuadField d) - α₂ i +
                ((u i).val : ImagQuadField d) +
                ((v i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
                (2 * (imagQuadDelta d hsf : ImagQuadField d)))
              0 (((2 * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) := by
  let δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hδ := coe_imagQuadDelta_ne_zero d hsf
  have hcard1 : Fintype.card (Fin g → ZMod (imagQuadDeltaNormSq d)) = 1 := by
    rw [Fintype.card_fun, ZMod.card, hN1, one_pow]
  have hsub1 : ∀ w : Fin g → ZMod (imagQuadDeltaNormSq d), w = 0 := by
    have : Subsingleton (Fin g → ZMod (imagQuadDeltaNormSq d)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact fun w ↦ Subsingleton.elim w 0
  rw [hermitianThetaVec_mul_deltaNormSq_left d hsf α₁ α₂ hW]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have huniv : (Finset.univ : Finset (Fin g → ZMod (imagQuadDeltaNormSq d))) = {0} := by
    ext w; simp [hsub1 w]
  rw [huniv, Finset.sum_singleton]
  congr 1
  refine hermitianThetaVec_congr_int d 0 (fun i ↦ ?_) _
  have hdiff :
      (α₁ i * δ + α₂ i - ((u i).val : ImagQuadField d) + ((v i).val : ImagQuadField d) * δ) /
          (2 * δ) -
        (α₁ i * δ + α₂ i + ((u i).val : ImagQuadField d) + ((v i).val : ImagQuadField d) * δ +
          2 * (((0 : Fin g → ZMod (imagQuadDeltaNormSq d)) i).val : ImagQuadField d)) / (2 * δ) =
      ((((-(u i).val : ℤ) : ImagQuadField d) + (0 : ℤ) * δ) /
        ((1 : ImagQuadField d) * δ)) := by
    simp only [Pi.zero_apply, ZMod.val_zero, CharP.cast_eq_zero, mul_zero, add_zero, Int.cast_zero,
      one_mul]
    push_cast; field_simp [hδ]; ring
  rw [hdiff]; dsimp only [δ]
  rw [← Nat.cast_one (R := ImagQuadField d),
    isIntegral_div_natCast_mul_imagQuadDelta_iff hsf zero_lt_one]
  exact ⟨by simp [hN1], by simp⟩

/-- **Counterexample to literal Proposition 2.1 for $d = 2$**: at $d = 2$
($|\delta|^2 = 2$), $g = 1$, $\alpha_1 = \alpha_2 = 0$, and $W = i I_1$, the literal RHS with the
extra sum over $w \in (\mathbb{Z}/|\delta|^2\mathbb{Z})^1$ strictly exceeds the LHS. -/
theorem not_hermitianThetaVec_mul_deltaNormSq_left_literal_two :
    let hsf2 : Squarefree 2 := Nat.prime_two.squarefree
    let W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    W.IsHermitianUpperHalf ∧
      hermitianThetaVec 2 (g := 1) 0 0 (((imagQuadDeltaNormSq 2 : ℕ) : ℂ) • W) *
          hermitianThetaVec 2 (g := 1) 0 0 W ≠
        ∑ u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2),
          ∑ v : Fin 1 → ZMod 2,
            ∑ w : Fin 1 → ZMod (imagQuadDeltaNormSq 2),
              hermitianThetaVec 2
                  (fun i ↦ ((0 : Fin 1 → ImagQuadField 2) i *
                      (imagQuadDelta 2 hsf2 : ImagQuadField 2) +
                    (0 : Fin 1 → ImagQuadField 2) i + ((u i).val : ImagQuadField 2) +
                    ((v i).val : ImagQuadField 2) * (imagQuadDelta 2 hsf2 : ImagQuadField 2) +
                    2 * ((w i).val : ImagQuadField 2)) /
                    (2 * (imagQuadDelta 2 hsf2 : ImagQuadField 2)))
                  0 (((2 * imagQuadDeltaNormSq 2 : ℕ) : ℂ) • W) *
                hermitianThetaVec 2
                  (fun i ↦ ((0 : Fin 1 → ImagQuadField 2) i *
                      (imagQuadDelta 2 hsf2 : ImagQuadField 2) -
                    (0 : Fin 1 → ImagQuadField 2) i + ((u i).val : ImagQuadField 2) +
                    ((v i).val : ImagQuadField 2) * (imagQuadDelta 2 hsf2 : ImagQuadField 2)) /
                    (2 * (imagQuadDelta 2 hsf2 : ImagQuadField 2)))
                  0 (((2 * imagQuadDeltaNormSq 2 : ℕ) : ℂ) • W) := by
  dsimp only
  have hsf2 : Squarefree 2 := Nat.prime_two.squarefree
  let δ2 : ImagQuadField 2 := (imagQuadDelta 2 hsf2 : ImagQuadField 2)
  have hN2 : imagQuadDeltaNormSq 2 = 2 :=
    imagQuadDeltaNormSq_of_mod_four_ne_one (by decide : (-(2 : ℤ)) % 4 ≠ 1)
  let W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  refine ⟨Matrix.IsHermitianUpperHalf.I_smul_one, fun heq ↦ ?_⟩
  rw [hermitianThetaVec_mul_deltaNormSq_left 2 hsf2 0 0 Matrix.IsHermitianUpperHalf.I_smul_one]
    at heq
  set W4 : Matrix (Fin 1) (Fin 1) ℂ :=
    (((4 : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
  have hW4_eq : (((2 * imagQuadDeltaNormSq 2 : ℕ) : ℂ) • W) = W4 := by
    simp only [W, W4, hN2, Nat.reduceMul, Nat.cast_ofNat, Complex.ofReal_ofNat]
  rw [hW4_eq] at heq
  simp only [Pi.zero_apply, zero_mul, add_zero, zero_add, zero_sub, neg_zero] at heq
  let term (u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2)) (v : Fin 1 → ZMod 2)
      (w : Fin 1 → ZMod (imagQuadDeltaNormSq 2)) : ℂ :=
    hermitianThetaVec 2 (fun i ↦ (((u i).val : ImagQuadField 2) +
        ((v i).val : ImagQuadField 2) * δ2 + 2 * ((w i).val : ImagQuadField 2)) / (2 * δ2)) 0 W4 *
      hermitianThetaVec 2 (fun i ↦ (((u i).val : ImagQuadField 2) +
        ((v i).val : ImagQuadField 2) * δ2) / (2 * δ2)) 0 W4
  have hterm_pos : ∀ u v w, 0 < (term u v w).re := fun u v w ↦ by
    dsimp only [term, W4]
    rw [Complex.mul_re, im_hermitianThetaVec_zero_ofReal_smul_I_smul_one 2 _ (by norm_num),
      im_hermitianThetaVec_zero_ofReal_smul_I_smul_one 2 _ (by norm_num), mul_zero, sub_zero]
    exact mul_pos (re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_pos 2 _ (by norm_num))
      (re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_pos 2 _ (by norm_num))
  let w₀ (u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2)) :
      Fin 1 → ZMod (imagQuadDeltaNormSq 2) := fun i ↦ ((u i).val : ZMod (imagQuadDeltaNormSq 2))
  let w₁ (u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2)) :
      Fin 1 → ZMod (imagQuadDeltaNormSq 2) := fun i ↦ 1 - w₀ u i
  have hrhs_split : ∀ u v, (∑ w : Fin 1 → ZMod (imagQuadDeltaNormSq 2), term u v w) =
      term u v (w₀ u) + term u v (w₁ u) := by
    intro u v
    have hlt0 : (w₀ u 0).val < 2 := by have h := ZMod.val_lt (w₀ u 0); omega
    have hw₁_val : (w₁ u 0).val = 1 - (w₀ u 0).val := by
      have h1 : (w₁ u 0).val < 2 := by have h := ZMod.val_lt (w₁ u 0); omega
      have hval1 : (1 : ZMod (imagQuadDeltaNormSq 2)).val = 1 := by
        have hv := ZMod.val_natCast (imagQuadDeltaNormSq 2) 1
        simpa [hN2] using hv
      have hsum0 : ((w₀ u 0 + w₁ u 0 : ZMod (imagQuadDeltaNormSq 2))).val = 1 := by
        have : w₀ u 0 + w₁ u 0 = 1 := by simp [w₁]
        rw [this, hval1]
      rw [ZMod.val_add] at hsum0
      have hmod : ((w₀ u 0).val + (w₁ u 0).val) % 2 = 1 := by simpa [hN2] using hsum0
      omega
    have hne : w₀ u ≠ w₁ u := fun h ↦ by
      have hval := congrArg ZMod.val (congrFun h 0); omega
    have huniv : (Finset.univ : Finset (Fin 1 → ZMod (imagQuadDeltaNormSq 2))) =
        {w₀ u, w₁ u} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hlt : (w 0).val < 2 := by have h := ZMod.val_lt (w 0); omega
      rcases (by omega : (w 0).val = (w₀ u 0).val ∨ (w 0).val = (w₁ u 0).val) with h1 | h2
      · left; funext i; rw [Fin.eq_zero i]; exact ZMod.val_injective _ h1
      · right; funext i; rw [Fin.eq_zero i]; exact ZMod.val_injective _ h2
    rw [huniv, Finset.sum_pair hne]
  have hdiff_eq :
      (∑ u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2),
        ∑ v : Fin 1 → ZMod 2, term u v (w₁ u)) = 0 := by
    have hsub :
        (∑ u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2),
          ∑ v : Fin 1 → ZMod 2, (term u v (w₀ u) + term u v (w₁ u))) -
        (∑ u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2),
          ∑ v : Fin 1 → ZMod 2, term u v (w₀ u)) = 0 := by
      have h0 := sub_eq_zero.mpr heq.symm
      rw [← h0]; congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hsplit := hrhs_split u v
        dsimp only [term] at hsplit ⊢
        exact hsplit.symm
      · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [term]; congr 1
        refine hermitianThetaVec_congr_int 2 0 (fun i ↦ ?_) W4
        have hδ := coe_imagQuadDelta_ne_zero 2 hsf2
        have hdiff :
            (((u i).val : ImagQuadField 2) + ((v i).val : ImagQuadField 2) * δ2 +
              2 * ((w₀ u i).val : ImagQuadField 2)) / (2 * δ2) -
            (-((u i).val : ImagQuadField 2) + ((v i).val : ImagQuadField 2) * δ2) / (2 * δ2) =
            (((((u i).val + (w₀ u i).val : ℤ) : ImagQuadField 2) + (0 : ℤ) * δ2) /
              ((1 : ImagQuadField 2) * δ2)) := by push_cast; field_simp [hδ]; ring
        rw [hdiff]; dsimp only [δ2]
        rw [← Nat.cast_one (R := ImagQuadField 2),
          isIntegral_div_natCast_mul_imagQuadDelta_iff hsf2 zero_lt_one]
        refine ⟨?_, by simp⟩
        have h0' : ((((u i).val + (w₀ u i).val : ℤ) : ZMod (imagQuadDeltaNormSq 2))) = 0 := by
          push_cast
          have hw0 : ((w₀ u i).val : ZMod (imagQuadDeltaNormSq 2)) = w₀ u i :=
            ZMod.natCast_zmod_val _
          rw [hw0]; dsimp only [w₀]
          have htwo : ((2 : ℕ) : ZMod (imagQuadDeltaNormSq 2)) = 0 := by
            have h : ((imagQuadDeltaNormSq 2 : ℕ) : ZMod (imagQuadDeltaNormSq 2)) = 0 :=
              ZMod.natCast_self _
            simpa only [hN2] using h
          calc (((u i).val : ℕ) : ZMod (imagQuadDeltaNormSq 2)) +
                (((u i).val : ℕ) : ZMod (imagQuadDeltaNormSq 2))
              = (((2 : ℕ) : ZMod (imagQuadDeltaNormSq 2)) *
                  (((u i).val : ℕ) : ZMod (imagQuadDeltaNormSq 2))) := by push_cast; ring
            _ = 0 := by rw [htwo, zero_mul]
        have h0'' : ((((u i).val + (w₀ u i).val : ℤ) : ZMod (1 * imagQuadDeltaNormSq 2))) = 0 := by
          have h1 : 1 * imagQuadDeltaNormSq 2 = imagQuadDeltaNormSq 2 := one_mul _
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr <| by
            rw [h1]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0'
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (1 * imagQuadDeltaNormSq 2)).mp h0''
    simpa [Finset.sum_add_distrib] using hsub
  have hre_pos :
      0 < (∑ u : Fin 1 → ZMod (2 * imagQuadDeltaNormSq 2),
        ∑ v : Fin 1 → ZMod 2, term u v (w₁ u)).re := by
    simp only [Complex.re_sum]
    exact Finset.sum_pos (fun u _ ↦ Finset.sum_pos (fun v _ ↦ hterm_pos u v (w₁ u))
      Finset.univ_nonempty) Finset.univ_nonempty
  rw [hdiff_eq, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

private noncomputable def prop11Mat (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    Matrix (Fin 2) (Fin 2) (ImagQuadField d) :=
  let δbar : ImagQuadField d := star (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(2 * δbar)⁻¹ else (2 * δbar)⁻¹

private noncomputable def prop11InvMat (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    Matrix (Fin 2) (Fin 2) (ImagQuadField d) :=
  let δbar : ImagQuadField d := star (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -δbar else δbar

private lemma prop11Mat_mul_inv (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    prop11Mat d hsf * prop11InvMat d hsf = 1 := by
  have hδbar := star_coe_imagQuadDelta_ne_zero d hsf
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [prop11Mat, prop11InvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, Matrix.one_apply]
  all_goals (field_simp [hδbar]; ring)

private lemma prop11InvMat_mul (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    prop11InvMat d hsf * prop11Mat d hsf = 1 := by
  have hδbar := star_coe_imagQuadDelta_ne_zero d hsf
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [prop11Mat, prop11InvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, Matrix.one_apply]
  all_goals (field_simp [hδbar]; ring)

/-- Invertible $2 \times 2$ transformation $T = \frac{1}{2\overline{\delta}}
\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \in \mathrm{GL}_2(K)$ for Proposition 2.2. -/
noncomputable def prop11GL (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    GL (Fin 2) (ImagQuadField d) :=
  ⟨prop11Mat d hsf, prop11InvMat d hsf, prop11Mat_mul_inv d hsf, prop11InvMat_mul d hsf⟩

private lemma prop11GL_inv_mem_intMat (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (prop11GL d hsf)⁻¹.val ∈ intMatAddSubgroup d 2 2 := by
  rw [mem_intMatAddSubgroup_iff]; intro i j
  change IsIntegral ℤ (prop11InvMat d hsf i j)
  fin_cases i <;> fin_cases j <;>
    simp [prop11InvMat, isIntegral_star_imagQuadDelta d hsf]

private lemma prop11GL_conjTranspose_mul_mul (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ : Fin 2 ↦ (((2 * imagQuadDeltaNormSq d : ℕ) : ℚ) : ℂ)
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ : Fin 2 ↦ (((1 : ℕ) : ℚ) : ℂ)
    (mapImagQuadComplex d (prop11GL d hsf).val)ᴴ * P *
      mapImagQuadComplex d (prop11GL d hsf).val = Q := by
  dsimp only
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  set δℂ : ℂ := imagQuadToComplex d δ
  have hδℂ : δℂ ≠ 0 := imagQuadToComplex_delta_ne_zero d hsf
  have hstar_δℂ : star δℂ ≠ 0 := by rwa [ne_eq, star_eq_zero]
  have hnorm : δℂ * star δℂ = ((imagQuadDeltaNormSq d : ℕ) : ℂ) :=
    imagQuadToComplex_delta_mul_star d hsf
  dsimp only [δℂ, δ] at hδℂ hstar_δℂ hnorm ⊢
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop11GL, prop11Mat, Matrix.of_apply,
      Fin.zero_eta, zero_ne_one, one_ne_zero, and_false,
      ↓reduceIte, map_inv₀, map_mul, map_ofNat, imagQuadToComplex_star,
      star_inv₀, star_mul', star_ofNat, star_star,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    push_cast; rw [← hnorm]; field_simp [hδℂ, hstar_δℂ]; ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop11GL, prop11Mat, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, map_inv₀, map_mul, map_neg, map_ofNat, imagQuadToComplex_star,
      star_inv₀, star_mul', star_ofNat, star_star,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hδℂ, hstar_δℂ]; ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop11GL, prop11Mat, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, map_inv₀, map_mul, map_neg, map_ofNat, imagQuadToComplex_star,
      star_inv₀, star_mul', star_ofNat, star_neg, star_star,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hδℂ, hstar_δℂ]; ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mapImagQuadComplex_apply, prop11GL, prop11Mat, Matrix.of_apply,
      Fin.mk_one, zero_ne_one, one_ne_zero, and_self, false_and, ↓reduceIte, map_inv₀,
      map_mul, map_neg, map_ofNat, imagQuadToComplex_star, star_inv₀, star_mul', star_ofNat,
      star_neg, star_star, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    push_cast; rw [← hnorm]; field_simp [hδℂ, hstar_δℂ]; ring

private noncomputable def prop11Rep (d : ℕ) [NeZero d] (hsf : Squarefree d) {g : ℕ}
    (u : Fin g → ZMod (2 * imagQuadDeltaNormSq d)) (v : Fin g → ZMod 2)
    (w : Fin g → ZMod (imagQuadDeltaNormSq d)) :
    Matrix (Fin g) (Fin 2) (ImagQuadField d) :=
  let δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦
    if j = 0 then
      (((u i).val : ImagQuadField d) + ((v i).val : ImagQuadField d) * δ +
        2 * ((w i).val : ImagQuadField d)) / (2 * δ)
    else
      (((u i).val : ImagQuadField d) + ((v i).val : ImagQuadField d) * δ) / (2 * δ)

private lemma prop11Rep_mem (d : ℕ) [NeZero d] (hsf : Squarefree d) {g : ℕ}
    (u : Fin g → ZMod (2 * imagQuadDeltaNormSq d)) (v : Fin g → ZMod 2)
    (w : Fin g → ZMod (imagQuadDeltaNormSq d)) :
    prop11Rep d hsf u v w ∈ rightMulIntMatAddSubgroup d g 2 ((prop11GL d hsf).val)ᴴ := by
  rw [mem_rightMulIntMatAddSubgroup_conjTranspose_iff, mem_intMatAddSubgroup_iff]
  have hδ := coe_imagQuadDelta_ne_zero d hsf
  intro i j
  rcases j with ⟨_ | _ | j, hj⟩
  · change IsIntegral ℤ ((prop11Rep d hsf u v w * (prop11InvMat d hsf)ᴴ) i 0)
    have hentry : (prop11Rep d hsf u v w * (prop11InvMat d hsf)ᴴ) i 0 =
        (((u i).val + (w i).val : ℤ) : ImagQuadField d) +
          (((v i).val : ℤ) : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, prop11Rep,
        prop11InvMat, Matrix.of_apply, zero_ne_one, one_ne_zero, false_and, ↓reduceIte,
        star_star]
      push_cast; field_simp [hδ]; ring
    rw [hentry]
    exact (isIntegral_intCast _).add
      ((isIntegral_intCast _).mul (RingOfIntegers.isIntegral_coe _))
  · change IsIntegral ℤ ((prop11Rep d hsf u v w * (prop11InvMat d hsf)ᴴ) i 1)
    have hentry : (prop11Rep d hsf u v w * (prop11InvMat d hsf)ᴴ) i 1 =
        (((w i).val : ℤ) : ImagQuadField d) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, prop11Rep,
        prop11InvMat, Matrix.of_apply, zero_ne_one, one_ne_zero, and_false, and_self,
        ↓reduceIte, star_neg, star_star]
      push_cast; field_simp [hδ]; ring
    rw [hentry]; exact isIntegral_intCast _
  · omega

private lemma prop11Rep_bijective (d : ℕ) [NeZero d] (hsf : Squarefree d) (g : ℕ) :
    Function.Bijective fun p :
        (Fin g → ZMod (2 * imagQuadDeltaNormSq d)) × (Fin g → ZMod 2) ×
          (Fin g → ZMod (imagQuadDeltaNormSq d)) ↦
      thetaGroupG1Mk d g 2 (prop11GL d hsf)
        ⟨prop11Rep d hsf p.1 p.2.1 p.2.2, prop11Rep_mem d hsf p.1 p.2.1 p.2.2⟩ := by
  set N : ℕ := imagQuadDeltaNormSq d
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hδ : δ ≠ 0 := coe_imagQuadDelta_ne_zero d hsf
  constructor
  · rintro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ h
    rw [thetaGroupG1Mk_eq_iff, mem_intMatAddSubgroup_iff] at h
    have huvw : ∀ i : Fin g, u₁ i = u₂ i ∧ v₁ i = v₂ i ∧ w₁ i = w₂ i := by
      intro i
      have hi1 := h i 1
      simp only [Matrix.sub_apply, prop11Rep, Matrix.of_apply, one_ne_zero, ↓reduceIte] at hi1
      have hdvd1 := (isIntegral_div_natCast_mul_imagQuadDelta_sub_iff hsf zero_lt_two
        ((u₁ i).val : ℤ) ((v₁ i).val : ℤ) ((u₂ i).val : ℤ) ((v₂ i).val : ℤ)).mp
        (by simpa [δ] using hi1)
      have hu : u₁ i = u₂ i := zmod_eq_of_dvd_sub_val hdvd1.1
      have hv : v₁ i = v₂ i := zmod_eq_of_dvd_sub_val hdvd1.2
      have hi0 := h i 0
      simp only [Matrix.sub_apply, prop11Rep, Matrix.of_apply, ↓reduceIte, hu, hv] at hi0
      have hi0' : (((w₁ i).val : ℤ) : ImagQuadField d) / δ -
          (((w₂ i).val : ℤ) : ImagQuadField d) / δ =
          (((u₂ i).val : ImagQuadField d) + ((v₂ i).val : ImagQuadField d) *
              (imagQuadDelta d hsf : ImagQuadField d) + 2 * ((w₁ i).val : ImagQuadField d)) /
            (2 * (imagQuadDelta d hsf : ImagQuadField d)) -
          (((u₂ i).val : ImagQuadField d) + ((v₂ i).val : ImagQuadField d) *
              (imagQuadDelta d hsf : ImagQuadField d) + 2 * ((w₂ i).val : ImagQuadField d)) /
            (2 * (imagQuadDelta d hsf : ImagQuadField d)) := by
        dsimp only [δ]; push_cast; field_simp [hδ]; ring
      rw [← hi0'] at hi0
      have hdvd0 := (isIntegral_div_natCast_mul_imagQuadDelta_sub_iff hsf zero_lt_one
        ((w₁ i).val : ℤ) 0 ((w₂ i).val : ℤ) 0).mp (by simpa [δ] using hi0)
      exact ⟨hu, hv, zmod_eq_of_dvd_sub_val (by simpa using hdvd0.1)⟩
    exact Prod.ext (funext fun i ↦ (huvw i).1)
      (Prod.ext (funext fun i ↦ (huvw i).2.1) (funext fun i ↦ (huvw i).2.2))
  · intro γ
    obtain ⟨x, rfl⟩ := thetaGroupG1Mk_surjective d g 2 (prop11GL d hsf) γ
    obtain ⟨M, hM, hMT⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x.2
    rw [mem_intMatAddSubgroup_iff] at hM
    choose a₀ b₀ hM₀ using fun i ↦
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf _).mp (hM i 0)
    choose a₁ b₁ hM₁ using fun i ↦
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf _).mp (hM i 1)
    let U (i : Fin g) : ℤ := a₀ i - a₁ i
    let V (i : Fin g) : ℤ := b₀ i - b₁ i
    let u : Fin g → ZMod (2 * N) := fun i ↦ (U i : ZMod (2 * N))
    let v : Fin g → ZMod 2 := fun i ↦ (V i : ZMod 2)
    let w : Fin g → ZMod N := fun i ↦
      ((a₁ i - (N : ℤ) * (intCast_sub_zmodVal_dvd (2 * N) (U i)).choose : ℤ) : ZMod N)
    refine ⟨(u, v, w), ?_⟩
    rw [thetaGroupG1Mk_eq_iff, ← hMT, mem_intMatAddSubgroup_iff]
    intro i j
    have hqu := (intCast_sub_zmodVal_dvd (2 * N) (U i)).choose_spec
    rcases j with ⟨_ | _ | j, hj⟩
    · change IsIntegral ℤ ((prop11Rep d hsf u v w - M * ((prop11GL d hsf).val)ᴴ) i 0)
      have hentry : (prop11Rep d hsf u v w - M * ((prop11GL d hsf).val)ᴴ) i 0 =
          (((((u i).val : ℤ) + 2 * ((w i).val : ℤ) - (a₀ i + a₁ i) : ℤ) : ImagQuadField d) +
            ((((v i).val : ℤ) - (b₀ i + b₁ i) : ℤ) : ImagQuadField d) * δ) / (2 * δ) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          prop11Rep, prop11GL, prop11Mat, Matrix.of_apply, zero_ne_one, false_and, ↓reduceIte,
          hM₀, hM₁, star_inv₀, star_ofNat, star_mul', star_star]
        dsimp only [δ] at hδ ⊢
        push_cast; field_simp [hδ]; ring
      rw [hentry]; dsimp only [δ]
      rw [← Nat.cast_two (R := ImagQuadField d),
        isIntegral_div_natCast_mul_imagQuadDelta_iff hsf zero_lt_two]
      obtain ⟨qw, hqw⟩ := intCast_sub_zmodVal_dvd N
        (a₁ i - (N : ℤ) * (intCast_sub_zmodVal_dvd (2 * N) (U i)).choose)
      obtain ⟨qv, hqv⟩ := intCast_sub_zmodVal_dvd 2 (V i)
      exact ⟨⟨qw, by dsimp only [u, w, U, N] at hqu hqw ⊢; push_cast at hqu hqw ⊢; linarith⟩,
        ⟨qv - b₁ i, by dsimp only [v, V] at hqv ⊢; push_cast at hqv ⊢; linarith⟩⟩
    · change IsIntegral ℤ ((prop11Rep d hsf u v w - M * ((prop11GL d hsf).val)ᴴ) i 1)
      have hentry : (prop11Rep d hsf u v w - M * ((prop11GL d hsf).val)ᴴ) i 1 =
          (((((u i).val : ℤ) - U i : ℤ) : ImagQuadField d) +
            ((((v i).val : ℤ) - V i : ℤ) : ImagQuadField d) * δ) / (2 * δ) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          prop11Rep, prop11GL, prop11Mat, Matrix.of_apply, zero_ne_one, one_ne_zero, and_false,
          and_self, ↓reduceIte, hM₀, hM₁, star_neg, star_inv₀, star_ofNat, star_mul', star_star]
        dsimp only [δ, U, V] at hδ ⊢
        push_cast; field_simp [hδ]; ring
      rw [hentry]; dsimp only [δ]
      rw [← Nat.cast_two (R := ImagQuadField d),
        isIntegral_div_natCast_mul_imagQuadDelta_iff hsf zero_lt_two]
      exact ⟨intCast_sub_zmodVal_dvd (2 * N) (U i),
        by exact_mod_cast intCast_sub_zmodVal_dvd 2 (V i)⟩
    · omega

/-- **Proposition 2.2**: for positive squarefree $d$, $g \in \mathbb{N}$,
$\alpha_1, \alpha_2 \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(W) \cdot
\Theta\begin{bmatrix} \alpha_2 \\ 0 \end{bmatrix}(W) =
\sum_{\substack{u \in (\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \\ v \in (\mathbb{Z}/2\mathbb{Z})^g \\
w \in (\mathbb{Z}/|\delta|^2\mathbb{Z})^g}}
\Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 + \alpha_2 + u + v\delta + 2w) \\ 0
\end{bmatrix}(2|\delta|^2 W) \cdot
\Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 - \alpha_2 + u + v\delta) \\ 0
\end{bmatrix}(2|\delta|^2 W).$$ -/
theorem hermitianThetaVec_mul_eq_sum (d : ℕ) [NeZero d] (hsf : Squarefree d)
    {g : ℕ} (α₁ α₂ : Fin g → ImagQuadField d)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaVec d α₁ 0 W * hermitianThetaVec d α₂ 0 W =
    ∑ u : Fin g → ZMod (2 * imagQuadDeltaNormSq d),
      ∑ v : Fin g → ZMod 2,
        ∑ w : Fin g → ZMod (imagQuadDeltaNormSq d),
          hermitianThetaVec d
              (fun i ↦ (α₁ i + α₂ i + ((u i).val : ImagQuadField d) +
                ((v i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) +
                2 * ((w i).val : ImagQuadField d)) /
                (2 * (imagQuadDelta d hsf : ImagQuadField d)))
              0 (((2 * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) *
            hermitianThetaVec d
              (fun i ↦ (α₁ i - α₂ i + ((u i).val : ImagQuadField d) +
                ((v i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
                (2 * (imagQuadDelta d hsf : ImagQuadField d)))
              0 (((2 * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) := by
  set N : ℕ := imagQuadDeltaNormSq d
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hδ : δ ≠ 0 := coe_imagQuadDelta_ne_zero d hsf
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun _ : Fin 2 ↦ (((2 * N : ℕ) : ℚ) : ℂ)
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun _ : Fin 2 ↦ (((1 : ℕ) : ℚ) : ℂ)
  have hP : P.PosDef := Matrix.PosDef.diagonal fun _ ↦
    RCLike.ofReal_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (imagQuadDeltaNormSq_pos d)))
  let A₀ : Matrix (Fin g) (Fin 2) (ImagQuadField d) :=
    Matrix.of fun i j ↦
      if j = 0 then (α₁ i + α₂ i) / (2 * δ) else (α₁ i - α₂ i) / (2 * δ)
  have hA₀_mul : A₀ * ((prop11GL d hsf)⁻¹.val)ᴴ =
      Matrix.of fun (i : Fin g) (j : Fin 2) ↦ if j = 0 then α₁ i else α₂ i := by
    have hinv : (prop11GL d hsf)⁻¹.val = prop11InvMat d hsf := rfl
    rw [hinv]
    apply Matrix.ext; intro i j
    fin_cases j
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, A₀, prop11InvMat]
      field_simp [hδ]; ring
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, A₀, prop11InvMat]
      field_simp [hδ]; ring
  have hbridge := hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1 d (prop11GL d hsf)
    (prop11GL_inv_mem_intMat d hsf) hP (prop11GL_conjTranspose_mul_mul d hsf) A₀ hW
    (fun p : (Fin g → ZMod (2 * N)) × (Fin g → ZMod 2) × (Fin g → ZMod N) ↦
      prop11Rep d hsf p.1 p.2.1 p.2.2)
    (fun p ↦ prop11Rep_mem d hsf p.1 p.2.1 p.2.2) (prop11Rep_bijective d hsf g)
  rw [hA₀_mul, hermitianThetaChar_diagonal_rat d
    (α := fun _ : Fin 2 ↦ ((1 : ℕ) : ℚ)) (fun _ ↦ Nat.cast_pos.mpr zero_lt_one) _ 0 hW,
    Fin.prod_univ_two] at hbridge
  simp only [Matrix.of_apply, Matrix.zero_apply, one_ne_zero, ↓reduceIte,
    Nat.cast_one, Rat.cast_one, one_smul] at hbridge
  change hermitianThetaVec d α₁ 0 W * hermitianThetaVec d α₂ 0 W = _ at hbridge
  rw [hbridge, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hermitianThetaChar_diagonal_rat d
    (α := fun _ : Fin 2 ↦ ((2 * N : ℕ) : ℚ))
    (fun _ ↦ Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (imagQuadDeltaNormSq_pos d))) _ 0 hW,
    Fin.prod_univ_two]
  simp only [Matrix.add_apply, A₀, prop11Rep, Matrix.of_apply,
    one_ne_zero, ↓reduceIte, Rat.cast_natCast]
  congr 1 <;> congr 1 <;> funext i <;> ring

end QuadraticRelations


end Papers.arxiv_2301_09243

end
