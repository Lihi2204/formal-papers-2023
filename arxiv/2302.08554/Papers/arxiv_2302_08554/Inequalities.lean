module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaïl Baaj, "Chebyshev distances
   associated to the second members of systems of Max-product/Lukasiewicz Fuzzy relational
   equations", arXiv:2302.08554 (v1), https://arxiv.org/abs/2302.08554v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08554.Background

/-!
# Residuation Inequalities for the Product and Łukasiewicz Triangular Norms

This module formalizes Section 3 of Ismaïl Baaj, "Chebyshev distances associated to the second
members of systems of Max-product/Lukasiewicz Fuzzy relational equations" (`arXiv:2302.08554v1`),
solving the two scalar shift inequalities in $\delta \in [0, 1]$ underlying the analytical
Chebyshev distance formulas:

1. **Section 3.1 (Product t-norm $T_P$ and Goguen implication $\to_{GG}$)**:
   For $x, y, z, u, \delta \in [0, 1]$,
   $$\underline{x}(\delta) \le u \cdot (y \to_{GG} \overline{z}(\delta)) \iff
     \sigma_{GG}(u, x, y, z) \le \delta,$$
   where $\sigma_{GG}(u, x, y, z) = \max\big((x - u)^+, \min(\varphi(u, x, y, z), (y - z)^+)\big)$
   with $\varphi(u, x, y, z) = \frac{(x y - u z)^+}{u + y}$ for $u > 0$ and $x$ for $u = 0$.
2. **Section 3.2 (Łukasiewicz t-norm $T_L$ and Łukasiewicz implication $\to_L$)**:
   For $x, y, z, u, \delta \in [0, 1]$ and $v = x + u - 1$,
   $$\underline{x}(\delta) \le \max\big(0, (y \to_L \overline{z}(\delta)) - u\big) \iff
     \sigma_L(u, x, y, z) \le \delta,$$
   where $\sigma_L(u, x, y, z) = \min\big(x, \max(v^+, \frac{(v + y - z)^+}{2})\big)$.

## Main declarations

- `phiGG`, `phiGG_of_pos`, `phiGG_zero`, `phiGG_nonneg`: auxiliary function $\varphi(u, x, y, z)$.
- `sigmaGG`, `coe_sigmaGG`, `lowerShift_le_mul_goguen_upperShift_iff`,
  `lowerShift_le_product_resid_upperShift_iff`, `isLeast_goguen_ineq_set`, `coe_sigmaGG_eq_sInf`:
  Section 3.1 threshold $\sigma_{GG}$, Proposition 2, and Theorem 2.
- `sigmaL`, `coe_sigmaL`, `lowerShift_le_lukasiewicz_upperShift_iff`,
  `lowerShift_le_lukasiewicz_resid_upperShift_iff`, `isLeast_lukasiewicz_ineq_set`,
  `coe_sigmaL_eq_sInf`: Section 3.2 threshold $\sigma_L$, Proposition 3, and Theorem 3.

## Source correspondence

From `main.tex` (Section 3.1–3.2):

-  / : `phiGG`, `sigmaGG`, `coe_sigmaGG`.
- : `lowerShift_le_mul_goguen_upperShift_iff`,
  `lowerShift_le_product_resid_upperShift_iff`.
-  / : `isLeast_goguen_ineq_set`, `coe_sigmaGG_eq_sInf`.
-  / : `sigmaL`, `coe_sigmaL`.
-  / : `lowerShift_le_lukasiewicz_upperShift_iff`,
  `lowerShift_le_lukasiewicz_resid_upperShift_iff`.
-  / : `isLeast_lukasiewicz_ineq_set`,
  `coe_sigmaL_eq_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08554

open unitInterval

/-! ### Section 3.1: Product t-norm $T = T_P$ -/

section ProductInequality

/-- Auxiliary ratio $\varphi(u, x, y, z)$ equal to $(x y - u z)^+ / (u + y)$ if $u > 0$,
and $x$ if $u = 0$. -/
noncomputable def phiGG (u x y z : unitInterval) : ℝ :=
  if (0 : ℝ) < (u : ℝ) then
    posPart ((x : ℝ) * (y : ℝ) - (u : ℝ) * (z : ℝ)) / ((u : ℝ) + (y : ℝ))
  else
    (x : ℝ)

/-- Definitional unfolding of `phiGG`. -/
lemma phiGG_def (u x y z : unitInterval) :
    phiGG u x y z =
      if (0 : ℝ) < (u : ℝ) then
        posPart ((x : ℝ) * (y : ℝ) - (u : ℝ) * (z : ℝ)) / ((u : ℝ) + (y : ℝ))
      else
        (x : ℝ) := rfl

/-- Evaluation of `phiGG` when $u > 0$. -/
lemma phiGG_of_pos {u : unitInterval} (hu : (0 : ℝ) < (u : ℝ)) (x y z : unitInterval) :
    phiGG u x y z =
      posPart ((x : ℝ) * (y : ℝ) - (u : ℝ) * (z : ℝ)) / ((u : ℝ) + (y : ℝ)) := by
  simp only [phiGG, hu, ↓reduceIte]

/-- Evaluation of `phiGG` when $u = 0$. -/
@[simp, grind =]
lemma phiGG_zero (x y z : unitInterval) : phiGG 0 x y z = (x : ℝ) := by
  simp [phiGG]

/-- Nonnegativity of `phiGG u x y z` for all $u, x, y, z \in [0, 1]$. -/
lemma phiGG_nonneg (u x y z : unitInterval) : 0 ≤ phiGG u x y z := by
  unfold phiGG
  split_ifs
  · exact div_nonneg (posPart_nonneg _) (by linarith [u.2.1, y.2.1])
  · exact x.2.1

/-- Threshold function
$\sigma_{GG}(u, x, y, z) = \max\big((x - u)^+, \min(\varphi(u, x, y, z), (y - z)^+)\big) \in [0, 1]$
for the product t-norm inequality. -/
noncomputable def sigmaGG (u x y z : unitInterval) : unitInterval :=
  ⟨max (posPart ((x : ℝ) - (u : ℝ)))
      (min (phiGG u x y z) (posPart ((y : ℝ) - (z : ℝ)))),
    le_max_of_le_left (posPart_nonneg _),
    max_le (posPart_le_iff.mpr ⟨by linarith [x.2.2, u.2.1], zero_le_one⟩)
      ((min_le_right _ _).trans (posPart_le_iff.mpr ⟨by linarith [y.2.2, z.2.1], zero_le_one⟩))⟩

/-- Real coercion of `sigmaGG u x y z`. -/
@[simp, grind =]
lemma coe_sigmaGG (u x y z : unitInterval) :
    (sigmaGG u x y z : ℝ) =
      max (posPart ((x : ℝ) - (u : ℝ)))
        (min (phiGG u x y z) (posPart ((y : ℝ) - (z : ℝ)))) := rfl

private lemma goguen_upperShift_eq_ite (y z δ : unitInterval) :
    (goguenImplication y (upperShift z δ) : ℝ) =
      if (y : ℝ) - (z : ℝ) ≤ (δ : ℝ) then 1 else ((z : ℝ) + (δ : ℝ)) / (y : ℝ) := by
  classical
  rw [goguenImplication_eq_ite]
  have hy_iff : y ≤ upperShift z δ ↔ (y : ℝ) - (z : ℝ) ≤ (δ : ℝ) := by
    rw [← Subtype.coe_le_coe, coe_upperShift, le_min_iff]
    exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, y.2.2⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hy_iff.mp h1) h2
  · exact absurd (hy_iff.mpr h2) h1
  · have hzδ : (z : ℝ) + (δ : ℝ) ≤ 1 := by linarith [y.2.2]
    rw [coe_upperShift, min_eq_left hzδ]

/-- **Proposition 2**: For all $x, y, z, u, \delta \in [0, 1]$,
$\underline{x}(\delta) \le u \cdot (y \to_{GG} \overline{z}(\delta)) \iff
\sigma_{GG}(u, x, y, z) \le \delta$. -/
theorem lowerShift_le_mul_goguen_upperShift_iff (x y z u δ : unitInterval) :
    (lowerShift x δ : ℝ) ≤ (u : ℝ) * (goguenImplication y (upperShift z δ) : ℝ) ↔
      sigmaGG u x y z ≤ δ := by
  rw [← Subtype.coe_le_coe, coe_sigmaGG, coe_lowerShift, goguen_upperShift_eq_ite]
  rcases eq_or_lt_of_le u.2.1 with hu0 | hupos
  · have hu : u = 0 := Subtype.ext hu0.symm
    subst hu
    simp only [Set.Icc.coe_zero, zero_mul, phiGG_zero, max_le_iff, posPart_le_iff, sub_zero,
      min_le_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ ⟨⟨by linarith, δ.2.1⟩, Or.inl (by linarith)⟩,
      fun ⟨⟨hx, _⟩, _⟩ ↦ ⟨by linarith, le_rfl⟩⟩
  · have huy_pos : (0 : ℝ) < (u : ℝ) + (y : ℝ) := by linarith [y.2.1]
    rw [phiGG_of_pos hupos]
    constructor
    · intro h
      have hxu : posPart ((x : ℝ) - (u : ℝ)) ≤ (δ : ℝ) := by
        rw [posPart_le_iff]
        refine ⟨?_, δ.2.1⟩
        by_cases hyz : (y : ℝ) - (z : ℝ) ≤ (δ : ℝ)
        · simp only [hyz, ↓reduceIte, mul_one] at h
          linarith [le_max_left ((x : ℝ) - (δ : ℝ)) 0]
        · simp only [hyz, ↓reduceIte] at h
          have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith [z.2.1, δ.2.1]
          have hfrac_le : ((z : ℝ) + (δ : ℝ)) / (y : ℝ) ≤ 1 :=
            (div_le_one hy_pos).mpr (by linarith)
          have hu_le : (u : ℝ) * (((z : ℝ) + (δ : ℝ)) / (y : ℝ)) ≤ (u : ℝ) :=
            mul_le_of_le_one_right u.2.1 hfrac_le
          linarith [le_max_left ((x : ℝ) - (δ : ℝ)) 0]
      refine max_le hxu (min_le_iff.mpr ?_)
      by_cases hyz : (y : ℝ) - (z : ℝ) ≤ (δ : ℝ)
      · exact Or.inr (posPart_le_iff.mpr ⟨hyz, δ.2.1⟩)
      · left
        simp only [hyz, ↓reduceIte] at h
        have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith [z.2.1, δ.2.1]
        have hxδ_le : (x : ℝ) - (δ : ℝ) ≤ (u : ℝ) * (((z : ℝ) + (δ : ℝ)) / (y : ℝ)) :=
          (le_max_left _ 0).trans h
        have hmul : ((x : ℝ) - (δ : ℝ)) * (y : ℝ) ≤ (u : ℝ) * ((z : ℝ) + (δ : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hxδ_le hy_pos.le
          have hcancel : (u : ℝ) * (((z : ℝ) + (δ : ℝ)) / (y : ℝ)) * (y : ℝ) =
              (u : ℝ) * ((z : ℝ) + (δ : ℝ)) := by
            rw [mul_assoc, div_mul_cancel₀ _ hy_pos.ne']
          linarith
        have hnum : (x : ℝ) * (y : ℝ) - (u : ℝ) * (z : ℝ) ≤
            (δ : ℝ) * ((u : ℝ) + (y : ℝ)) := by linarith
        rw [div_le_iff₀ huy_pos, posPart_le_iff]
        exact ⟨hnum, mul_nonneg δ.2.1 huy_pos.le⟩
    · intro h
      rcases max_le_iff.mp h with ⟨hxu, hmin⟩
      have hx_le_uδ : (x : ℝ) ≤ (u : ℝ) + (δ : ℝ) := by
        linarith [(posPart_le_iff.mp hxu).1]
      by_cases hyz : (y : ℝ) - (z : ℝ) ≤ (δ : ℝ)
      · simp only [hyz, ↓reduceIte, mul_one]
        exact max_le (by linarith) u.2.1
      · simp only [hyz, ↓reduceIte]
        have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith [z.2.1, δ.2.1]
        have hphi : posPart ((x : ℝ) * (y : ℝ) - (u : ℝ) * (z : ℝ)) / ((u : ℝ) + (y : ℝ)) ≤
            (δ : ℝ) := by
          rcases min_le_iff.mp hmin with h1 | h2
          · exact h1
          · exact absurd (posPart_le_iff.mp h2).1 hyz
        have hnum : (x : ℝ) * (y : ℝ) - (u : ℝ) * (z : ℝ) ≤ (δ : ℝ) * ((u : ℝ) + (y : ℝ)) :=
          (posPart_le_iff.mp ((div_le_iff₀ huy_pos).mp hphi)).1
        have hmul : ((x : ℝ) - (δ : ℝ)) * (y : ℝ) ≤ (u : ℝ) * ((z : ℝ) + (δ : ℝ)) := by
          linarith
        have hdiv : (x : ℝ) - (δ : ℝ) ≤ (u : ℝ) * (((z : ℝ) + (δ : ℝ)) / (y : ℝ)) := by
          rw [← mul_div_assoc, le_div_iff₀ hy_pos]
          exact hmul
        exact max_le hdiv (mul_nonneg u.2.1 (div_nonneg (by linarith [z.2.1, δ.2.1]) hy_pos.le))

/-- Bundled `TNorm.product` version of **Proposition 2**:
$\underline{x}(\delta) \le T_P(u, \mathcal{I}_{T_P}(y, \overline{z}(\delta))) \iff
\sigma_{GG}(u, x, y, z) \le \delta$. -/
theorem lowerShift_le_product_resid_upperShift_iff (x y z u δ : unitInterval) :
    lowerShift x δ ≤ TNorm.product u (TNorm.product.resid y (upperShift z δ)) ↔
      sigmaGG u x y z ≤ δ := by
  rw [← Subtype.coe_le_coe, TNorm.product_apply, product_resid_eq_goguen]
  exact lowerShift_le_mul_goguen_upperShift_iff x y z u δ

/-- **Theorem 2**: $\sigma_{GG}(u, x, y, z)$ is the least element of
$\{\delta \in [0, 1] \mid \underline{x}(\delta) \le u \cdot (y \to_{GG} \overline{z}(\delta))\}$. -/
theorem isLeast_goguen_ineq_set (x y z u : unitInterval) :
    IsLeast
      {δ : unitInterval | lowerShift x δ ≤ TNorm.product u (TNorm.product.resid y (upperShift z δ))}
      (sigmaGG u x y z) :=
  ⟨(lowerShift_le_product_resid_upperShift_iff x y z u _).mpr le_rfl,
    fun _ hδ ↦ (lowerShift_le_product_resid_upperShift_iff x y z u _).mp hδ⟩

/-- Infimum form of **Theorem 2**. -/
theorem coe_sigmaGG_eq_sInf (x y z u : unitInterval) :
    (sigmaGG u x y z : ℝ) =
      sInf (Subtype.val ''
        {δ : unitInterval |
          lowerShift x δ ≤ TNorm.product u (TNorm.product.resid y (upperShift z δ))}) := by
  have hleast := isLeast_goguen_ineq_set x y z u
  refine le_antisymm ?_ (csInf_le ⟨0, by rintro _ ⟨δ, _, rfl⟩; exact δ.2.1⟩ ⟨_, hleast.1, rfl⟩)
  refine le_csInf ⟨(sigmaGG u x y z : ℝ), ⟨_, hleast.1, rfl⟩⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact Subtype.coe_le_coe.mpr (hleast.2 hδ)

end ProductInequality

/-! ### Section 3.2: Łukasiewicz's t-norm $T = T_L$ -/

section LukasiewiczInequality

/-- Threshold function
$\sigma_L(u, x, y, z) = \min\big(x, \max((x + u - 1)^+, \frac{(x + u - 1 + y - z)^+}{2})\big)
\in [0, 1]$ for the Łukasiewicz t-norm inequality. -/
noncomputable def sigmaL (u x y z : unitInterval) : unitInterval :=
  let v : ℝ := (x : ℝ) + (u : ℝ) - 1
  ⟨min (x : ℝ) (max (posPart v) (posPart (v + (y : ℝ) - (z : ℝ)) / 2)),
    le_min x.2.1 (le_max_of_le_left (posPart_nonneg _)),
    (min_le_left _ _).trans x.2.2⟩

/-- Real coercion of `sigmaL u x y z`. -/
@[simp, grind =]
lemma coe_sigmaL (u x y z : unitInterval) :
    (sigmaL u x y z : ℝ) =
      min (x : ℝ)
        (max (posPart ((x : ℝ) + (u : ℝ) - 1))
          (posPart ((x : ℝ) + (u : ℝ) - 1 + (y : ℝ) - (z : ℝ)) / 2)) := rfl

private lemma lukasiewicz_upperShift_eq_ite (y z δ : unitInterval) :
    (lukasiewiczImplication y (upperShift z δ) : ℝ) =
      if (y : ℝ) - (z : ℝ) ≤ (δ : ℝ) then 1 else 1 - (y : ℝ) + (z : ℝ) + (δ : ℝ) := by
  rw [coe_lukasiewiczImplication, coe_upperShift]
  by_cases hyz : (y : ℝ) - (z : ℝ) ≤ (δ : ℝ)
  · simp only [hyz, ↓reduceIte, min_eq_left_iff]
    rcases le_total ((z : ℝ) + (δ : ℝ)) 1 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [y.2.2]
  · simp only [hyz, ↓reduceIte]
    have hzδ : (z : ℝ) + (δ : ℝ) ≤ 1 := by linarith [y.2.2]
    rw [min_eq_left hzδ, min_eq_right (by linarith)]
    ring

/-- **Proposition 3**:
For all $x, y, z, u, \delta \in [0, 1]$,
$\underline{x}(\delta) \le \max\big(0, (y \to_L \overline{z}(\delta)) - u\big) \iff
\sigma_L(u, x, y, z) \le \delta$. -/
theorem lowerShift_le_lukasiewicz_upperShift_iff (x y z u δ : unitInterval) :
    (lowerShift x δ : ℝ) ≤
        max 0 ((lukasiewiczImplication y (upperShift z δ) : ℝ) - (u : ℝ)) ↔
      sigmaL u x y z ≤ δ := by
  rw [← Subtype.coe_le_coe, coe_sigmaL, coe_lowerShift, lukasiewicz_upperShift_eq_ite]
  by_cases hxδ : (x : ℝ) ≤ (δ : ℝ)
  · constructor
    · intro _
      exact (min_le_left _ _).trans hxδ
    · intro _
      exact max_le ((sub_nonpos.mpr hxδ).trans (le_max_left _ _)) (le_max_left _ _)
  · have hmin_iff :
        min (x : ℝ)
          (max (posPart ((x : ℝ) + (u : ℝ) - 1))
            (posPart ((x : ℝ) + (u : ℝ) - 1 + (y : ℝ) - (z : ℝ)) / 2)) ≤ (δ : ℝ) ↔
        max (posPart ((x : ℝ) + (u : ℝ) - 1))
          (posPart ((x : ℝ) + (u : ℝ) - 1 + (y : ℝ) - (z : ℝ)) / 2) ≤ (δ : ℝ) := by
      rw [min_le_iff]
      exact ⟨fun h ↦ h.resolve_left hxδ, fun h ↦ Or.inr h⟩
    rw [hmin_iff, max_le_iff]
    by_cases hyz : (y : ℝ) - (z : ℝ) ≤ (δ : ℝ)
    · simp only [hyz, ↓reduceIte, max_le_iff]
      constructor
      · intro h
        have hf : (x : ℝ) + (u : ℝ) - 1 ≤ (δ : ℝ) := by
          rcases le_max_iff.mp h.1 with h0 | h1 <;> linarith
        refine ⟨posPart_le_iff.mpr ⟨hf, δ.2.1⟩, ?_⟩
        rw [div_le_iff₀ zero_lt_two, posPart_le_iff]
        exact ⟨by linarith, mul_nonneg δ.2.1 zero_le_two⟩
      · rintro ⟨hf, _⟩
        have hxu : (x : ℝ) + (u : ℝ) - 1 ≤ (δ : ℝ) := (posPart_le_iff.mp hf).1
        exact ⟨le_max_of_le_right (by linarith), le_max_left _ _⟩
    · simp only [hyz, ↓reduceIte, max_le_iff]
      constructor
      · intro h
        have hg_lin : (x : ℝ) + (u : ℝ) - 1 + (y : ℝ) - (z : ℝ) ≤ 2 * (δ : ℝ) := by
          rcases le_max_iff.mp h.1 with h0 | h1 <;> linarith
        refine ⟨posPart_le_iff.mpr ⟨by linarith, δ.2.1⟩, ?_⟩
        rw [div_le_iff₀ zero_lt_two, posPart_le_iff]
        exact ⟨by linarith, mul_nonneg δ.2.1 zero_le_two⟩
      · rintro ⟨_, hg⟩
        have hg_lin : (x : ℝ) + (u : ℝ) - 1 + (y : ℝ) - (z : ℝ) ≤ 2 * (δ : ℝ) := by
          linarith [(posPart_le_iff.mp ((div_le_iff₀ zero_lt_two).mp hg)).1]
        exact ⟨le_max_of_le_right (by linarith), le_max_left _ _⟩

/-- Bundled `TNorm.lukasiewicz` version of **Proposition 3**:
$\underline{x}(\delta) \le T_L(1 - u, \mathcal{I}_{T_L}(y, \overline{z}(\delta))) \iff
\sigma_L(u, x, y, z) \le \delta$. -/
theorem lowerShift_le_lukasiewicz_resid_upperShift_iff (x y z u δ : unitInterval) :
    lowerShift x δ ≤
        TNorm.lukasiewicz (unitInterval.symm u)
          (TNorm.lukasiewicz.resid y (upperShift z δ)) ↔
      sigmaL u x y z ≤ δ := by
  rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz, unitInterval.coe_symm_eq,
    lukasiewicz_resid_eq_lukasiewicz]
  have hrhs :
      max 0 ((1 - (u : ℝ)) + (lukasiewiczImplication y (upperShift z δ) : ℝ) - 1) =
        max 0 ((lukasiewiczImplication y (upperShift z δ) : ℝ) - (u : ℝ)) := by
    congr 1
    ring
  rw [hrhs]
  exact lowerShift_le_lukasiewicz_upperShift_iff x y z u δ

/-- **Theorem 3**: $\sigma_L(u, x, y, z)$ is the least element of
$\{\delta \in [0, 1] \mid \underline{x}(\delta) \le
\max(0, (y \to_L \overline{z}(\delta)) - u)\}$. -/
theorem isLeast_lukasiewicz_ineq_set (x y z u : unitInterval) :
    IsLeast
      {δ : unitInterval |
        lowerShift x δ ≤
          TNorm.lukasiewicz (unitInterval.symm u)
            (TNorm.lukasiewicz.resid y (upperShift z δ))}
      (sigmaL u x y z) :=
  ⟨(lowerShift_le_lukasiewicz_resid_upperShift_iff x y z u _).mpr le_rfl,
    fun _ hδ ↦ (lowerShift_le_lukasiewicz_resid_upperShift_iff x y z u _).mp hδ⟩

/-- Infimum form of **Theorem 3**. -/
theorem coe_sigmaL_eq_sInf (x y z u : unitInterval) :
    (sigmaL u x y z : ℝ) =
      sInf (Subtype.val ''
        {δ : unitInterval |
          lowerShift x δ ≤
            TNorm.lukasiewicz (unitInterval.symm u)
              (TNorm.lukasiewicz.resid y (upperShift z δ))}) := by
  have hleast := isLeast_lukasiewicz_ineq_set x y z u
  refine le_antisymm ?_ (csInf_le ⟨0, by rintro _ ⟨δ, _, rfl⟩; exact δ.2.1⟩ ⟨_, hleast.1, rfl⟩)
  refine le_csInf ⟨(sigmaL u x y z : ℝ), ⟨_, hleast.1, rfl⟩⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact Subtype.coe_le_coe.mpr (hleast.2 hδ)

end LukasiewiczInequality

end Papers.arxiv_2302_08554
