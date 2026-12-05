module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Lamothe, Alain Haït, Emmanuel
   Rachelson, Claudio Contardo, Bernard Gendron, "On the integration of Dantzig-Wolfe and
   Fenchel decompositions via directional normalizations", arXiv:2303.15573,
   https://arxiv.org/abs/2303.15573. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15573.Defs
public import PaperLib.Optimization.IntegerProgramming.ValidCutCone
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Intercept and Directional Normalizations for Fenchel Separation

Formalization of Section 4.2 of Lamothe, Haït, Rachelson, Contardo, and Gendron
(`arXiv:2303.15573`), proved under standard Lean axioms:

1. **General `|φ d| ≤ 1` extreme-point-to-facet correspondence**
   (`isExtremeRay_of_mem_extremePoints_abs_le_one_general`,
   `isFacet_of_mem_extremePoints_abs_le_one`, `isFacet_of_mem_extremePoints_interceptNorm`,
   `isFacet_of_mem_extremePoints_dirNorm`).
2. **Intercept normalization `|π₀| ≤ 1`** (`interceptNorm_weak_duality`,
   `exists_isInterceptDualFeasible_iff_mem_pointedCone`, `interceptNorm_bddAbove_iff_feasible`,
   `interceptNorm_strong_duality`, `pointedCone_eq_univ_of_zero_mem_interior`,
   `interceptNorm_shift_equiv`).
3. **Directional normalization `|(x̂ - x̌) ⬝ᵥ π| ≤ 1`** (`dirNorm_weak_duality`,
   `dirNorm_bddAbove_iff_line_inter`, `dirNorm_strong_duality`,
   `dirNorm_optimal_boundary_segment`, `dirNorm_unbounded_optimal_set_of_orth_valid`,
   `exists_dirNorm_unbounded_optimal_hexagon_fin2`).
-/

public section

namespace Papers.arxiv_2303_15573

open Filter Set Topology
open scoped Matrix

/-! ### 1. General `|φ d| ≤ 1` extreme-point-to-facet correspondence -/

section ExtremePointsAndFacets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_mem_validCutSet_aux {Q₂ : Set E} {c₁ c₂ : StrongDual ℝ E × ℝ}
    (hc₁ : c₁ ∈ Optimization.IntegerProgramming.validCutSet Q₂)
    (hc₂ : c₂ ∈ Optimization.IntegerProgramming.validCutSet Q₂) :
    c₁ + c₂ ∈ Optimization.IntegerProgramming.validCutSet Q₂ := by
  rw [Optimization.IntegerProgramming.mem_validCutSet_iff] at hc₁ hc₂ ⊢
  intro x hx; simp only [Prod.fst_add, Prod.snd_add, add_apply]; linarith [hc₁ x hx, hc₂ x hx]

private lemma smul_mem_validCutSet_aux {Q₂ : Set E} {r : ℝ} (hr : 0 ≤ r)
    {c : StrongDual ℝ E × ℝ} (hc : c ∈ Optimization.IntegerProgramming.validCutSet Q₂) :
    r • c ∈ Optimization.IntegerProgramming.validCutSet Q₂ := by
  rw [Optimization.IntegerProgramming.mem_validCutSet_iff] at hc ⊢
  intro x hx; simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hc x hx) hr

private lemma eq_zero_of_mem_validCutSet_of_neg_mem_aux {Q₂ : Set E}
    (htop : affineSpan ℝ Q₂ = ⊤) (hne : Q₂.Nonempty) {d : StrongDual ℝ E × ℝ}
    (hd : d ∈ Optimization.IntegerProgramming.validCutSet Q₂)
    (hnd : -d ∈ Optimization.IntegerProgramming.validCutSet Q₂) : d = 0 := by
  rw [Optimization.IntegerProgramming.mem_validCutSet_iff] at hd hnd
  obtain ⟨x₀, hx₀⟩ := hne
  have heq : ∀ x ∈ Q₂, d.1 x = d.2 := fun x hx ↦
    le_antisymm (hd x hx) (by have h2 : -d.1 x ≤ -d.2 := hnd x hx; linarith)
  have hker : vectorSpan ℝ Q₂ ≤ LinearMap.ker d.1.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    change d.1 (y₁ - y₂) = 0; rw [map_sub, heq y₁ hy₁, heq y₂ hy₂, sub_self]
  have hd1 : d.1 = 0 := by
    ext v; refine hker ?_
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]; trivial
  exact Prod.ext hd1 (by have h := heq x₀ hx₀; rw [hd1, zero_apply] at h; exact h.symm)

/-- **General `|φ d| ≤ 1` extreme-ray theorem**: for a nonempty full-dimensional set `Q₂` and any
linear functional `φ`, every nonzero extreme point `c` of `{d ∈ validCutSet Q₂ | |φ d| ≤ 1}`
satisfies `|φ c| = 1` and generates an extreme ray of `validCutSet Q₂`. -/
theorem isExtremeRay_of_mem_extremePoints_abs_le_one_general {Q₂ : Set E}
    (hne : Q₂.Nonempty) (htop : affineSpan ℝ Q₂ = ⊤)
    (φ : Module.Dual ℝ (StrongDual ℝ E × ℝ)) {c : StrongDual ℝ E × ℝ}
    (hc : c ∈ Set.extremePoints ℝ
      {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | |φ d| ≤ 1})
    (hc_ne : c ≠ 0) :
    |φ c| = 1 ∧
      ∀ c₁ ∈ Optimization.IntegerProgramming.validCutSet Q₂,
      ∀ c₂ ∈ Optimization.IntegerProgramming.validCutSet Q₂, c = c₁ + c₂ →
        ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ c₁ = r₁ • c ∧ c₂ = r₂ • c := by
  set S : Set (StrongDual ℝ E × ℝ) :=
    {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | |φ d| ≤ 1}
  have hcS : c ∈ S := hc.1
  have habs : |φ c| = 1 := by
    by_contra hne1
    have hlt1 : |φ c| < 1 := lt_of_le_of_ne hcS.2 hne1
    have hden : 0 < 1 + |φ c| := by linarith [abs_nonneg (φ c)]
    let t : ℝ := 2 / (1 + |φ c|)
    have ht1 : 1 < t := by dsimp [t]; rw [one_lt_div hden]; linarith
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htcS : t • c ∈ S := ⟨smul_mem_validCutSet_aux ht0.le hcS.1, by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos ht0]
      dsimp [t]; rw [div_mul_eq_mul_div, div_le_one hden]; linarith⟩
    have h0S : (0 : StrongDual ℝ E × ℝ) ∈ S :=
      ⟨Optimization.IntegerProgramming.mem_validCutSet_iff.mpr fun _ _ ↦ by simp, by simp⟩
    exact hc_ne (hc.2 h0S htcS ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1),
      inv_pos.mpr ht0, sub_add_cancel 1 t⁻¹, by simp [smul_smul, inv_mul_cancel₀ ht0.ne']⟩).symm
  refine ⟨habs, fun c₁ hc₁ c₂ hc₂ hadd ↦ ?_⟩
  set s : ℝ := φ c
  have hs_sq : s * s = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).mp habs with h | h <;> simp [s, h]
  let r₁ : ℝ := s * φ c₁; let r₂ : ℝ := s * φ c₂
  have hr_sum : r₁ + r₂ = 1 := by
    calc r₁ + r₂ = s * φ (c₁ + c₂) := by rw [map_add]; ring
      _ = 1 := by rw [← hadd]; exact hs_sq
  let v : StrongDual ℝ E × ℝ := c₁ - r₁ • c
  have hφv : φ v = 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul, r₁]
    rw [show s * φ c₁ * φ c = (s * s) * φ c₁ by ring, hs_sq, one_mul, sub_self]
  have hM : 0 < 1 + |r₁| + |r₂| := by linarith [abs_nonneg r₁, abs_nonneg r₂]
  let ε : ℝ := (1 + |r₁| + |r₂|)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr hM
  have hεr₁ : ε * |r₁| ≤ 1 := by rw [inv_mul_le_iff₀ hM]; linarith [abs_nonneg r₂]
  have hεr₂ : ε * |r₂| ≤ 1 := by rw [inv_mul_le_iff₀ hM]; linarith [abs_nonneg r₁]
  have hpert (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : c + (σ * ε) • v ∈ S := by
    have heq : c + (σ * ε) • v = (1 + σ * ε * r₂) • c₁ + (1 - σ * ε * r₁) • c₂ := by
      rw [show r₂ = 1 - r₁ by linarith, show v = c₁ - r₁ • (c₁ + c₂) from by rw [← hadd]]
      conv_lhs => rw [hadd]
      module
    have hnn1 : 0 ≤ 1 + σ * ε * r₂ := by
      rcases hσ with rfl | rfl <;> nlinarith [neg_abs_le r₂, le_abs_self r₂]
    have hnn2 : 0 ≤ 1 - σ * ε * r₁ := by
      rcases hσ with rfl | rfl <;> nlinarith [neg_abs_le r₁, le_abs_self r₁]
    exact ⟨heq ▸ add_mem_validCutSet_aux (smul_mem_validCutSet_aux hnn1 hc₁)
        (smul_mem_validCutSet_aux hnn2 hc₂),
      by rw [map_add, map_smul, hφv, smul_zero, add_zero]; exact habs.le⟩
  have hv0 : v = 0 :=
    (smul_eq_zero.mp (by
      simpa using congrArg (· - c) (hc.2 (hpert 1 (Or.inl rfl)) (hpert (-1) (Or.inr rfl))
        ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, by module⟩))
      ).resolve_left hε0.ne'
  have hc₁_eq : c₁ = r₁ • c := sub_eq_zero.mp hv0
  have hc₂_eq : c₂ = r₂ • c := by
    rw [eq_sub_of_add_eq' hadd.symm, hc₁_eq, show r₂ = 1 - r₁ by linarith]; module
  have hnn : ∀ {r : ℝ} {d : StrongDual ℝ E × ℝ},
      d ∈ Optimization.IntegerProgramming.validCutSet Q₂ → d = r • c → 0 ≤ r := by
    intro r d hd hdeq; by_contra hlt; push Not at hlt
    have hpos : 0 < -r := by linarith
    have heq : -c = (-r)⁻¹ • d := by
      rw [hdeq, smul_smul, show (-r)⁻¹ * r = -1 by field_simp [hlt.ne]]; module
    exact hc_ne (eq_zero_of_mem_validCutSet_of_neg_mem_aux htop hne hcS.1
      (heq ▸ smul_mem_validCutSet_aux (inv_nonneg.mpr hpos.le) hd))
  exact ⟨r₁, r₂, hnn hc₁ hc₁_eq, hnn hc₂ hc₂_eq, hc₁_eq, hc₂_eq⟩

/-- **General `|φ d| ≤ 1` extreme-point-to-facet theorem**: for a nonempty full-dimensional convex
polyhedron `Q₂`, any extreme point `c` of `{d ∈ validCutSet Q₂ | |φ d| ≤ 1}` strictly separating
some `xCheck` induces a facet `{x ∈ Q₂ | c.1 x = c.2}` of `Q₂`. -/
theorem isFacet_of_mem_extremePoints_abs_le_one [FiniteDimensional ℝ E] {Q₂ : Set E}
    (hne : Q₂.Nonempty) (hQ₂ : TauCeti.IsConvexPolyhedron Q₂) (htop : affineSpan ℝ Q₂ = ⊤)
    (φ : Module.Dual ℝ (StrongDual ℝ E × ℝ)) {c : StrongDual ℝ E × ℝ}
    (hc : c ∈ Set.extremePoints ℝ
      {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | |φ d| ≤ 1})
    {xCheck : E} (hsep : c.2 < c.1 xCheck) :
    Convex.IsFacet Q₂ {x ∈ Q₂ | c.1 x = c.2} := by
  have hc_ne : c ≠ 0 := by rintro rfl; simp at hsep
  have hc_nontriv : ∀ r : ℝ, 0 < r → c ≠ r • ((0 : StrongDual ℝ E), (1 : ℝ)) := by
    rintro r hr rfl
    simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, smul_eq_mul, mul_one, zero_apply] at hsep
    linarith
  exact Optimization.IntegerProgramming.isFacet_of_extremeRay_validCutCone hne hQ₂ htop hc.1.1
    hc_ne hc_nontriv (isExtremeRay_of_mem_extremePoints_abs_le_one_general hne htop φ hc hc_ne).2

private noncomputable def cutPairEquiv {n : Type*} [Fintype n] :
    ((n → ℝ) × ℝ) ≃ₗ[ℝ] (StrongDual ℝ (n → ℝ) × ℝ) :=
  let _ := Classical.decEq n
  { toFun := fun p ↦ Optimization.IntegerProgramming.linearCutToCutPair ⟨p.1, p.2⟩
    invFun := fun d ↦ (fun i ↦ d.1 (Pi.single i 1), d.2)
    map_add' := fun p q ↦ Prod.ext (by ext x; simp [add_dotProduct]) (by simp)
    map_smul' := fun r p ↦ Prod.ext (by ext x; simp [smul_dotProduct]) (by simp)
    left_inv := fun p ↦ Prod.ext (by ext i; simp [dotProduct, Pi.single_apply]) (by simp)
    right_inv := fun d ↦ Prod.ext (by
      ext x
      have hx : x = ∑ i : n, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx]
      simp only [Optimization.IntegerProgramming.linearCutToCutPair_fst_apply, dotProduct,
        map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) (by simp) }

private lemma isFacet_of_mem_extremePoints_linearCut_abs {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hne : Q₂.Nonempty) (hQ₂ : TauCeti.IsConvexPolyhedron Q₂)
    (htop : affineSpan ℝ Q₂ = ⊤) (φ : Module.Dual ℝ (StrongDual ℝ (n → ℝ) × ℝ))
    {S : Set ((n → ℝ) × ℝ)}
    (hS : ∀ p : (n → ℝ) × ℝ, p ∈ S ↔ (∀ x ∈ Q₂, p.1 ⬝ᵥ x ≤ p.2) ∧ |φ (cutPairEquiv p)| ≤ 1)
    {cut : Optimization.LinearCut n} {xCheck : n → ℝ}
    (hc : (cut.coeff, cut.rhs) ∈ Set.extremePoints ℝ S) (hsep : 0 < sepObj xCheck cut) :
    Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} := by
  have himg : cutPairEquiv '' S =
      {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | |φ d| ≤ 1} := by
    ext d; constructor
    · rintro ⟨p, hp, rfl⟩; obtain ⟨hv, hφ⟩ := (hS p).mp hp
      exact ⟨Optimization.IntegerProgramming.mem_validCutSet_iff.mpr fun x hx ↦ by
        simpa [cutPairEquiv] using hv x hx, hφ⟩
    · rintro ⟨hd, hφ⟩
      refine ⟨cutPairEquiv.symm d, (hS _).mpr ⟨fun x hx ↦ ?_, by simpa using hφ⟩,
        cutPairEquiv.apply_symm_apply d⟩
      have hdx := (Optimization.IntegerProgramming.mem_validCutSet_iff.mp hd) x hx
      rw [← cutPairEquiv.apply_symm_apply d] at hdx; simpa [cutPairEquiv] using hdx
  have hc' : cutPairEquiv (cut.coeff, cut.rhs) ∈ Set.extremePoints ℝ
      {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | |φ d| ≤ 1} := by
    rw [← himg]; refine ⟨⟨(cut.coeff, cut.rhs), hc.1, rfl⟩, ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ ⟨a, b, ha, hb, hab, heq⟩
    exact congrArg cutPairEquiv (hc.2 hy₁ hy₂ ⟨a, b, ha, hb, hab, cutPairEquiv.injective (by
      simpa [map_add, map_smul] using heq)⟩)
  simpa [cutPairEquiv] using isFacet_of_mem_extremePoints_abs_le_one hne hQ₂ htop φ hc'
    (by rw [sepObj_apply] at hsep; simpa [cutPairEquiv] using sub_pos.mp hsep)

/-- **Intercept-normalized extreme points induce facets**: every strictly separating extreme point
of `{(π, π₀) | IsInterceptNormCutFeasible Q₂ ⟨π, π₀⟩}` defines a facet of `Q₂`. -/
theorem isFacet_of_mem_extremePoints_interceptNorm {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hne : Q₂.Nonempty) (hQ₂ : TauCeti.IsConvexPolyhedron Q₂)
    (htop : affineSpan ℝ Q₂ = ⊤) {cut : Optimization.LinearCut n} {xCheck : n → ℝ}
    (hc : (cut.coeff, cut.rhs) ∈ Set.extremePoints ℝ
      {p : (n → ℝ) × ℝ | IsInterceptNormCutFeasible Q₂ ⟨p.1, p.2⟩})
    (hsep : 0 < sepObj xCheck cut) :
    Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} :=
  isFacet_of_mem_extremePoints_linearCut_abs hne hQ₂ htop
    (LinearMap.snd ℝ (StrongDual ℝ (n → ℝ)) ℝ)
    (fun p ↦ by simp [isInterceptNormCutFeasible_iff, cutPairEquiv]) hc hsep

/-- **Directionally normalized extreme points induce facets**: every strictly separating extreme
point of `{(π, π₀) | IsDirNormCutFeasible Q₂ xHat xCheck ⟨π, π₀⟩}` defines a facet of `Q₂`. -/
theorem isFacet_of_mem_extremePoints_dirNorm {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hne : Q₂.Nonempty) (hQ₂ : TauCeti.IsConvexPolyhedron Q₂)
    (htop : affineSpan ℝ Q₂ = ⊤) {xHat xCheck : n → ℝ} {cut : Optimization.LinearCut n}
    (hc : (cut.coeff, cut.rhs) ∈ Set.extremePoints ℝ
      {p : (n → ℝ) × ℝ | IsDirNormCutFeasible Q₂ xHat xCheck ⟨p.1, p.2⟩})
    (hsep : 0 < sepObj xCheck cut) :
    Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} :=
  isFacet_of_mem_extremePoints_linearCut_abs hne hQ₂ htop
    { toFun := fun d ↦ d.1 (xHat - xCheck)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun p ↦ by simp [isDirNormCutFeasible_iff, cutPairEquiv, dotProduct_comm]) hc hsep

end ExtremePointsAndFacets

/-! ### 2. Shared polytope and absolute-value LP duality helpers -/

section SharedDualityHelpers

private lemma exists_extremeEnum_of_isCompactPolyhedron {n : Type*} [Finite n]
    {Q₂ : Set (n → ℝ)} (hQ₂ : Convex.IsCompactPolyhedron Q₂) :
    ∃ (k : ℕ) (pts : Fin k → n → ℝ),
      (∀ j, pts j ∈ Q₂) ∧ Q₂ = convexHull ℝ (Set.range pts) ∧
      PointedCone.hull ℝ Q₂ = PointedCone.hull ℝ (Set.range pts) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨_, hpoly⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hQ₂
  let V : Finset (n → ℝ) := hpoly.extremePoints_finite.toFinset
  have hVcoe : (V : Set (n → ℝ)) = Q₂.extremePoints ℝ := hpoly.extremePoints_finite.coe_toFinset
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let pts : Fin V.card → n → ℝ := fun j ↦ (eV j).1
  have hrange : Set.range pts = (V : Set (n → ℝ)) := by
    ext y; exact ⟨by rintro ⟨j, rfl⟩; exact (eV j).2, fun hy ↦ ⟨eV.symm ⟨y, hy⟩, by simp [pts]⟩⟩
  have hQeq : Q₂ = convexHull ℝ (Set.range pts) := hrange ▸ hVcoe ▸ hpoly.convexHull_extremePoints
  have hsub : Set.range pts ⊆ Q₂ := hrange ▸ hVcoe ▸ extremePoints_subset
  refine ⟨V.card, pts, fun j ↦ hsub ⟨j, rfl⟩, hQeq,
    le_antisymm (Submodule.span_le.mpr (hQeq ▸ convexHull_min
      (PointedCone.subset_hull (R := ℝ)) (PointedCone.hull ℝ (Set.range pts)).convex))
      (Submodule.span_mono hsub)⟩

private lemma exists_dotProduct_eq_dual {n : Type*} [Fintype n] (F : Module.Dual ℝ (n → ℝ)) :
    ∃ π : n → ℝ, ∀ x : n → ℝ, π ⬝ᵥ x = F x := by
  classical
  refine ⟨fun i ↦ F (Pi.single i 1), fun x ↦ ?_⟩
  conv_rhs => rw [show x = ∑ i : n, x i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma not_bddAbove_of_ray {n : Type*} [Fintype n] {xCheck : n → ℝ}
    {P : Optimization.LinearCut n → Prop} {cut : Optimization.LinearCut n}
    (hpos : 0 < sepObj xCheck cut)
    (hray : ∀ α : ℝ, 0 ≤ α → P ⟨α • cut.coeff, α * cut.rhs⟩) :
    ¬ BddAbove (sepObj xCheck '' {c | P c}) := by
  rintro ⟨M, hM⟩; let α : ℝ := max 0 ((M + 1) / sepObj xCheck cut)
  have hle := hM ⟨_, hray α (le_max_left _ _), rfl⟩; rw [sepObj_smul] at hle
  have hge := mul_le_mul_of_nonneg_right (le_max_right 0 ((M + 1) / sepObj xCheck cut)) hpos.le
  rw [div_mul_cancel₀ _ hpos.ne'] at hge; linarith

private lemma max_pos_sub_max_neg (z : ℝ) : max z 0 - max (-z) 0 = z := by
  rcases le_total 0 z with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private lemma absNorm_weak_duality {n I : Type*} [Fintype n] [Fintype I]
    {Q₂ : Set (n → ℝ)} {xCheck d : n → ℝ} {d₀ : ℝ} {cut : Optimization.LinearCut n}
    {pts : I → n → ℝ} {lam : I → ℝ} {z : ℝ}
    (hvalid : ∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs)
    (habs : |d ⬝ᵥ cut.coeff - d₀ * cut.rhs| ≤ 1)
    (hpts : ∀ i, pts i ∈ Q₂) (hnn : ∀ i, 0 ≤ lam i)
    (hcomb : ∑ i, lam i • pts i = xCheck + z • d) (hsum : ∑ i, lam i = 1 + z * d₀) :
    sepObj xCheck cut ≤ |z| := by
  rw [sepObj_apply]
  have hle : cut.coeff ⬝ᵥ (xCheck + z • d) ≤ (1 + z * d₀) * cut.rhs := by
    calc cut.coeff ⬝ᵥ (xCheck + z • d) = ∑ i, lam i * (cut.coeff ⬝ᵥ pts i) := by
          rw [← hcomb, dotProduct_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]
      _ ≤ ∑ i, lam i * cut.rhs :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvalid _ (hpts i)) (hnn i)
      _ = (1 + z * d₀) * cut.rhs := by rw [← Finset.sum_mul, hsum]
  have hlin : cut.coeff ⬝ᵥ (xCheck + z • d) = cut.coeff ⬝ᵥ xCheck + z * (d ⬝ᵥ cut.coeff) := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm d]
  have hbd : -(z * (d ⬝ᵥ cut.coeff - d₀ * cut.rhs)) ≤ |z| :=
    (le_abs_self _).trans ((by rw [abs_neg, abs_mul] :
      |-(z * (d ⬝ᵥ cut.coeff - d₀ * cut.rhs))| = |z| * |d ⬝ᵥ cut.coeff - d₀ * cut.rhs|).trans_le
      ((mul_le_mul_of_nonneg_left habs (abs_nonneg z)).trans_eq (mul_one _)))
  linarith

private lemma absNorm_lp_strong_duality {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} {k : ℕ} {pts : Fin k → n → ℝ}
    (hpts : ∀ j, pts j ∈ Q₂) (hQrange : Q₂ = convexHull ℝ (Set.range pts))
    {xCheck d : n → ℝ} {d₀ : ℝ}
    (hfeas : ∃ (lam₀ : Fin k → ℝ) (z₀ : ℝ), (∀ j, 0 ≤ lam₀ j) ∧
      ∑ j, lam₀ j • pts j = xCheck + z₀ • d ∧ ∑ j, lam₀ j = 1 + z₀ * d₀) :
    ∃ (cut : Optimization.LinearCut n) (lam : Fin k → ℝ) (z : ℝ),
      (∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs) ∧ |d ⬝ᵥ cut.coeff - d₀ * cut.rhs| ≤ 1 ∧
      (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j • pts j = xCheck + z • d ∧
      ∑ j, lam j = 1 + z * d₀ ∧ sepObj xCheck cut = |z| := by
  classical
  let A : Matrix (n ⊕ Unit) (Fin k ⊕ Fin 2) ℝ := Matrix.of fun r col ↦
    match r, col with
    | .inl i, .inl j => pts j i | .inl i, .inr j => if j = 0 then -d i else d i
    | .inr (), .inl _ => 1 | .inr (), .inr j => if j = 0 then -d₀ else d₀
  let b : n ⊕ Unit → ℝ := Sum.elim xCheck (fun _ ↦ 1)
  let c : Fin k ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hP : ∃ u, LinearProgramming.IsPrimalFeasible A b u := by
    obtain ⟨lam₀, z₀, hnn, hcomb, hsum⟩ := hfeas
    have hsplit (a : ℝ) : -a * max z₀ 0 + a * max (-z₀) 0 = -a * z₀ := by
      calc -a * max z₀ 0 + a * max (-z₀) 0 = -a * (max z₀ 0 - max (-z₀) 0) := by ring
        _ = -a * z₀ := by rw [max_pos_sub_max_neg]
    refine ⟨Sum.elim lam₀ ![max z₀ 0, max (-z₀) 0], funext fun r ↦ ?_,
      Sum.rec hnn (fun j ↦ by fin_cases j <;> simp)⟩
    rcases r with i | ⟨⟩
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hi := congrFun hcomb i
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [show ∑ j : Fin k, pts j i * lam₀ j = xCheck i + z₀ * d i by
            rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, hsplit (d i)]; ring
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, one_mul, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.succ_ne_self, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hsum, hsplit d₀]; ring
  have hD : ∃ y, LinearProgramming.IsDualFeasible A c y :=
    ⟨0, fun col ↦ by rcases col with j | j <;> simp [c]⟩
  obtain ⟨u, y, hu_opt, hy_opt, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  have hu := hu_opt.isPrimalFeasible; have hy := hy_opt.isDualFeasible
  let cut : Optimization.LinearCut n := ⟨fun i ↦ y (.inl i), -y (.inr ())⟩
  let lam : Fin k → ℝ := fun j ↦ u (.inl j); let z : ℝ := u (.inr 0) - u (.inr 1)
  have hvalid : ∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs := by
    have hv : cut.ValidFor (Set.range pts) := Optimization.LinearCut.validFor_iff.mpr <| by
      rintro _ ⟨j, rfl⟩; have hj := hy.le (.inl j)
      simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, one_mul, Sum.elim_inl] at hj
      rw [show cut.coeff ⬝ᵥ pts j = ∑ i : n, pts j i * y (.inl i) by
        simp [cut, dotProduct, mul_comm]]
      change _ ≤ -y (.inr ()); linarith
    exact fun x hx ↦ (Optimization.LinearCut.validFor_iff.mp hv.convexHull) x (hQrange ▸ hx)
  have habs : |d ⬝ᵥ cut.coeff - d₀ * cut.rhs| ≤ 1 := by
    have h0 := hy.le (.inr 0); have h1 := hy.le (.inr 1)
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h0 h1
    rw [show d ⬝ᵥ cut.coeff = ∑ i : n, d i * y (.inl i) from rfl, abs_le]
    exact ⟨by change -1 ≤ _ - d₀ * (-y (.inr ())); linarith,
      by change _ - d₀ * (-y (.inr ())) ≤ 1; linarith⟩
  have hcomb : ∑ j, lam j • pts j = xCheck + z • d := funext fun i ↦ by
    have hi := congrFun hu.mulVec_eq (.inl i)
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self] at hi
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam, z]
    rw [show ∑ j : Fin k, u (.inl j) * pts j i = ∑ j : Fin k, pts j i * u (.inl j) from
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]; linarith
  have hsum : ∑ j, lam j = 1 + z * d₀ := by
    have h1 := congrFun hu.mulVec_eq (.inr ())
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inr, one_mul, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self] at h1
    dsimp [lam, z]; linarith
  have hobj : sepObj xCheck cut = u (.inr 0) + u (.inr 1) := by
    have hby : b ⬝ᵥ y = sepObj xCheck cut := by
      rw [sepObj_apply]; simp only [b, cut, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Sum.elim_inl, Sum.elim_inr, one_mul, sub_neg_eq_add]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hcu : c ⬝ᵥ u = u (.inr 0) + u (.inr 1) := by
      simp [c, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    linarith
  exact ⟨cut, lam, z, hvalid, habs, fun j ↦ hu.nonneg (.inl j), hcomb, hsum,
    le_antisymm (absNorm_weak_duality hvalid habs hpts (fun j ↦ hu.nonneg (.inl j)) hcomb hsum)
      (hobj ▸ abs_le.mpr ⟨by linarith [hu.nonneg (.inr 0), hu.nonneg (.inr 1)],
        by linarith [hu.nonneg (.inr 0), hu.nonneg (.inr 1)]⟩)⟩

end SharedDualityHelpers

/-! ### 3. Intercept normalization `|π₀| ≤ 1` -/

section InterceptNormalization

/-- **Weak duality for intercept normalization**: for any intercept-normalized valid cut `cut` and
intercept dual feasible `(pts, lam, z)`, `sepObj xCheck cut ≤ |z|`. -/
theorem interceptNorm_weak_duality {n I : Type*} [Fintype n] [Fintype I]
    {Q₂ : Set (n → ℝ)} {xCheck : n → ℝ} {cut : Optimization.LinearCut n}
    {pts : I → n → ℝ} {lam : I → ℝ} {z : ℝ}
    (hcut : IsInterceptNormCutFeasible Q₂ cut)
    (hdual : IsInterceptDualFeasible Q₂ xCheck pts lam z) :
    sepObj xCheck cut ≤ |z| := by
  obtain ⟨hvalid, habs⟩ := isInterceptNormCutFeasible_iff.mp hcut
  obtain ⟨hpts, hnn, hcomb, hsum⟩ := isInterceptDualFeasible_iff.mp hdual
  exact absNorm_weak_duality (d := 0) (d₀ := 1) hvalid (by simpa using habs)
    hpts hnn (by simpa using hcomb) (by simpa using hsum)

/-- **Intercept dual feasibility equals conical hull membership**: there exists a finite intercept
dual feasible solution for `xCheck` iff `xCheck ∈ PointedCone.hull ℝ Q₂`. -/
theorem exists_isInterceptDualFeasible_iff_mem_pointedCone {n : Type*}
    {Q₂ : Set (n → ℝ)} {xCheck : n → ℝ} :
    (∃ (k : ℕ) (pts : Fin k → n → ℝ) (lam : Fin k → ℝ) (z : ℝ),
        IsInterceptDualFeasible Q₂ xCheck pts lam z) ↔
      xCheck ∈ (PointedCone.hull ℝ Q₂ : Set (n → ℝ)) := by
  constructor
  · rintro ⟨k, pts, lam, z, h⟩
    obtain ⟨hpts, hnn, hcomb, -⟩ := isInterceptDualFeasible_iff.mp h
    exact hcomb ▸ (PointedCone.hull ℝ Q₂).sum_mem fun i _ ↦
      PointedCone.smul_mem _ (hnn i) (PointedCone.subset_hull (hpts i))
  · intro hx
    obtain ⟨w, hsupp, hnn, hsum⟩ := PointedCone.mem_hull_set.mp hx
    let e : Fin w.support.card ≃ w.support := w.support.equivFin.symm
    refine ⟨w.support.card, fun i ↦ (e i).1, fun i ↦ w (e i).1,
      (∑ i : Fin w.support.card, w (e i).1) - 1, isInterceptDualFeasible_iff.mpr
        ⟨fun i ↦ hsupp (e i).2, fun i ↦ hnn (e i).1, ?_, by ring⟩⟩
    calc ∑ i : Fin w.support.card, w (e i).1 • (e i).1
        = ∑ y : w.support, w y.1 • y.1 := Equiv.sum_comp e (fun y : w.support ↦ w y.1 • y.1)
      _ = xCheck := by rw [Finset.sum_coe_sort w.support (fun y ↦ w y • y)]; exact hsum

/-- **Boundedness criterion for intercept normalization**: for a compact convex polyhedron `Q₂`,
the intercept-normalized separation subproblem is bounded above iff
`xCheck ∈ PointedCone.hull ℝ Q₂`. -/
theorem interceptNorm_bddAbove_iff_feasible {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hQ₂ : Convex.IsCompactPolyhedron Q₂) (xCheck : n → ℝ) :
    BddAbove (sepObj xCheck '' {cut | IsInterceptNormCutFeasible Q₂ cut}) ↔
      xCheck ∈ (PointedCone.hull ℝ Q₂ : Set (n → ℝ)) := by
  constructor
  · intro hbdd; by_contra hnot
    obtain ⟨k, pts, _, _, hcone⟩ := exists_extremeEnum_of_isCompactPolyhedron hQ₂
    have hfg : (PointedCone.hull ℝ Q₂).FG := by
      rw [hcone]; exact Submodule.fg_span (Set.finite_range pts)
    obtain ⟨F, hF_nn, hF_neg⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero hfg hnot
    obtain ⟨π, hπ⟩ := exists_dotProduct_eq_dual (-F)
    exact not_bddAbove_of_ray (cut := ⟨π, 0⟩) (by rw [sepObj_apply, hπ]; simpa using hF_neg)
      (fun α hα ↦ isInterceptNormCutFeasible_iff.mpr ⟨fun y hy ↦ by
        have hFy : π ⬝ᵥ y ≤ 0 := by rw [hπ]; simpa using hF_nn y (PointedCone.subset_hull hy)
        rw [smul_dotProduct, smul_eq_mul, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos hα hFy,
        by simp⟩) hbdd
  · intro hx
    obtain ⟨k, pts, lam, z, hdual⟩ := exists_isInterceptDualFeasible_iff_mem_pointedCone.mpr hx
    exact ⟨|z|, by rintro _ ⟨cut, hcut, rfl⟩; exact interceptNorm_weak_duality hcut hdual⟩

/-- **Strong duality for intercept normalization**: for a compact convex polyhedron `Q₂` and
`xCheck ∈ PointedCone.hull ℝ Q₂`, primal and dual optima attain `sepObj xCheck cut = |z|`. -/
theorem interceptNorm_strong_duality {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hQ₂ : Convex.IsCompactPolyhedron Q₂) {xCheck : n → ℝ}
    (hx : xCheck ∈ (PointedCone.hull ℝ Q₂ : Set (n → ℝ))) :
    ∃ (cut : Optimization.LinearCut n) (k : ℕ) (pts : Fin k → n → ℝ) (lam : Fin k → ℝ) (z : ℝ),
      IsInterceptNormCutFeasible Q₂ cut ∧
      IsInterceptDualFeasible Q₂ xCheck pts lam z ∧
      sepObj xCheck cut = |z| ∧
      (∀ cut', IsInterceptNormCutFeasible Q₂ cut' → sepObj xCheck cut' ≤ sepObj xCheck cut) ∧
      (∀ (k' : ℕ) (pts' : Fin k' → n → ℝ) (lam' : Fin k' → ℝ) (z' : ℝ),
        IsInterceptDualFeasible Q₂ xCheck pts' lam' z' → |z| ≤ |z'|) := by
  classical
  obtain ⟨k, pts, hpts, hQrange, hcone⟩ := exists_extremeEnum_of_isCompactPolyhedron hQ₂
  have hfeas : ∃ (lam₀ : Fin k → ℝ) (z₀ : ℝ), (∀ j, 0 ≤ lam₀ j) ∧
      ∑ j, lam₀ j • pts j = xCheck + z₀ • (0 : n → ℝ) ∧ ∑ j, lam₀ j = 1 + z₀ * 1 := by
    rw [hcone] at hx
    obtain ⟨w, hsupp, hnn, hsum⟩ := PointedCone.mem_hull_set.mp hx
    have hrep : ∀ y : w.support, ∃ j : Fin k, pts j = y.1 := fun y ↦ hsupp y.2
    choose rep hrep using hrep
    let lam₀ : Fin k → ℝ := fun j ↦ ∑ y : w.support, if rep y = j then w y.1 else 0
    refine ⟨lam₀, (∑ j, lam₀ j) - 1,
      fun j ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact hnn y.1; rfl], ?_, by ring⟩
    simp only [smul_zero, add_zero]
    calc ∑ j : Fin k, lam₀ j • pts j
        = ∑ j : Fin k, ∑ y : w.support, (if rep y = j then w y.1 else 0) • pts j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [lam₀, Finset.sum_smul]
      _ = ∑ y : w.support, ∑ j : Fin k, (if rep y = j then w y.1 else 0) • pts j :=
          Finset.sum_comm
      _ = ∑ y : w.support, w y.1 • y.1 := Finset.sum_congr rfl fun y _ ↦ by simp [hrep y]
      _ = xCheck := by rw [Finset.sum_coe_sort w.support (fun y ↦ w y • y)]; exact hsum
  obtain ⟨cut, lam, z, hvalid, habs, hnn, hcomb, hsum, heq⟩ :=
    absNorm_lp_strong_duality hpts hQrange hfeas
  have hcut : IsInterceptNormCutFeasible Q₂ cut :=
    isInterceptNormCutFeasible_iff.mpr ⟨hvalid, by simpa using habs⟩
  have hdual : IsInterceptDualFeasible Q₂ xCheck pts lam z :=
    isInterceptDualFeasible_iff.mpr ⟨hpts, hnn, by simpa using hcomb, by simpa using hsum⟩
  exact ⟨cut, k, pts, lam, z, hcut, hdual, heq,
    fun cut' hc' ↦ (interceptNorm_weak_duality hc' hdual).trans_eq heq.symm,
    fun _ _ _ _ hd' ↦ heq ▸ interceptNorm_weak_duality hcut hd'⟩

/-- If `0 ∈ interior Q₂`, then the pointed cone generated by `Q₂` is the entire ambient space. -/
theorem pointedCone_eq_univ_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q₂ : Set E} (h0 : (0 : E) ∈ interior Q₂) :
    (PointedCone.hull ℝ Q₂ : Set E) = Set.univ := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  rw [Set.eq_univ_iff_forall]; intro x
  by_cases hx0 : x = 0
  · subst hx0; exact (PointedCone.hull ℝ Q₂).zero_mem
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let t : ℝ := (r / 2) / ‖x‖; have ht : 0 < t := div_pos (half_pos hr) hnx
    have htx : t • x ∈ Q₂ := hr_sub (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_cancel₀ _ hnx.ne']; linarith)
    simpa [inv_smul_smul₀ ht.ne'] using PointedCone.smul_mem (PointedCone.hull ℝ Q₂)
      (inv_nonneg.mpr ht.le) (PointedCone.subset_hull htx)

/-- **Translation equivalence for intercept normalization**: shifting `Q₂` by `-x₀` for
`x₀ ∈ interior Q₂` places `0` in the interior, gives a violation-preserving bijection of valid
cuts, and guarantees boundedness of the shifted intercept-normalized separation subproblem. -/
theorem interceptNorm_shift_equiv {n : Type*} [Fintype n] {Q₂ : Set (n → ℝ)} {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ interior Q₂) (xCheck : n → ℝ) :
    let Q₂' : Set (n → ℝ) := (fun y ↦ y - x₀) '' Q₂
    (0 : n → ℝ) ∈ interior Q₂' ∧
    (∀ cut : Optimization.LinearCut n,
      IsSepCutFeasible Q₂' ⟨cut.coeff, cut.rhs - cut.coeff ⬝ᵥ x₀⟩ ↔ IsSepCutFeasible Q₂ cut) ∧
    (∀ cut : Optimization.LinearCut n,
      sepObj (xCheck - x₀) ⟨cut.coeff, cut.rhs - cut.coeff ⬝ᵥ x₀⟩ = sepObj xCheck cut) ∧
    BddAbove (sepObj (xCheck - x₀) '' {cut | IsInterceptNormCutFeasible Q₂' cut}) := by
  intro Q₂'
  have h0_int : (0 : n → ℝ) ∈ interior Q₂' :=
    (Homeomorph.image_interior (Homeomorph.subRight x₀) Q₂).symm ▸ ⟨x₀, hx₀, sub_self x₀⟩
  refine ⟨h0_int, fun cut ↦ ?_,
    fun cut ↦ by rw [sepObj_apply, sepObj_apply, dotProduct_sub]; ring, ?_⟩
  · simp only [isSepCutFeasible_iff]
    exact ⟨fun h y hy ↦ by have := h (y - x₀) ⟨y, hy, rfl⟩; rw [dotProduct_sub] at this; linarith,
      by rintro h _ ⟨y, hy, rfl⟩; rw [dotProduct_sub]; linarith [h y hy]⟩
  · obtain ⟨k, pts, lam, z, hdual⟩ := exists_isInterceptDualFeasible_iff_mem_pointedCone.mpr
      (by rw [pointedCone_eq_univ_of_zero_mem_interior h0_int]; trivial)
    exact ⟨|z|, by rintro _ ⟨cut, hcut, rfl⟩; exact interceptNorm_weak_duality hcut hdual⟩

end InterceptNormalization

/-! ### 4. Directional normalization `|(x̂ - x̌) ⬝ᵥ π| ≤ 1` -/

section DirectionalNormalization

/-- **Weak duality for directional normalization**: for any directionally normalized valid cut
`cut` and directional dual feasible `(pts, lam, z)`, `sepObj xCheck cut ≤ |z|`. -/
theorem dirNorm_weak_duality {n I : Type*} [Fintype n] [Fintype I]
    {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ} {cut : Optimization.LinearCut n}
    {pts : I → n → ℝ} {lam : I → ℝ} {z : ℝ}
    (hcut : IsDirNormCutFeasible Q₂ xHat xCheck cut)
    (hdual : IsDirDualFeasible Q₂ xHat xCheck pts lam z) :
    sepObj xCheck cut ≤ |z| := by
  obtain ⟨hvalid, habs⟩ := isDirNormCutFeasible_iff.mp hcut
  obtain ⟨hpts, hnn, hcomb, hsum⟩ := isDirDualFeasible_iff.mp hdual
  exact absNorm_weak_duality (d := xHat - xCheck) (d₀ := 0) hvalid (by simpa using habs)
    hpts hnn (by rw [hcomb, smul_sub, sub_smul, one_smul]; abel) (by simpa using hsum)

/-- **Boundedness criterion for directional normalization**: for a compact convex polyhedron `Q₂`,
the directionally normalized separation subproblem is bounded above iff the affine line through
`xHat` and `xCheck` intersects `Q₂`. -/
theorem dirNorm_bddAbove_iff_line_inter {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hQ₂ : Convex.IsCompactPolyhedron Q₂) (xHat xCheck : n → ℝ) :
    BddAbove (sepObj xCheck '' {cut | IsDirNormCutFeasible Q₂ xHat xCheck cut}) ↔
      ∃ z : ℝ, z • xHat + (1 - z) • xCheck ∈ Q₂ := by
  constructor
  · intro hbdd; by_contra hnot; push Not at hnot
    let L : AffineSubspace ℝ (n → ℝ) :=
      AffineSubspace.mk' xCheck (Submodule.span ℝ {xHat - xCheck})
    have hL_mem (y : n → ℝ) :
        y ∈ (L : Set (n → ℝ)) ↔ ∃ z : ℝ, y = z • xHat + (1 - z) • xCheck := by
      change y ∈ L ↔ _; rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by
        rw [eq_add_of_sub_eq' hz.symm, smul_sub, sub_smul, one_smul]; abel⟩,
        fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz, smul_sub, sub_smul, one_smul]; abel⟩⟩
    have hdisj : Disjoint Q₂ (L : Set (n → ℝ)) := Set.disjoint_left.mpr fun y hyQ hyL ↦ by
      obtain ⟨z, rfl⟩ := (hL_mem y).mp hyL; exact hnot z hyQ
    obtain ⟨f, u, v, hfQ, huv, hfL⟩ := geometric_hahn_banach_compact_closed
      hQ₂.convex hQ₂.isCompact L.convex L.isClosed_of_finiteDimensional hdisj
    obtain ⟨π, hπ'⟩ := exists_dotProduct_eq_dual f.toLinearMap
    have hπ (x : n → ℝ) : π ⬝ᵥ x = f x := hπ' x
    have horth : (xHat - xCheck) ⬝ᵥ π = 0 := by
      rw [dotProduct_comm, hπ]; by_contra hne0
      let z : ℝ := (v - f xCheck - 1) / f (xHat - xCheck)
      have hgt := hfL _ ((hL_mem _).mpr ⟨z, rfl⟩)
      rw [show f (z • xHat + (1 - z) • xCheck) = f xCheck + z * f (xHat - xCheck) by
        simp only [map_add, map_smul, map_sub, smul_eq_mul]; ring] at hgt
      have hmul : z * f (xHat - xCheck) = v - f xCheck - 1 := div_mul_cancel₀ _ hne0
      linarith
    exact not_bddAbove_of_ray (cut := ⟨π, u⟩)
      (by rw [sepObj_apply, hπ]; linarith [hfL xCheck ((hL_mem xCheck).mpr ⟨0, by simp⟩)])
      (fun α hα ↦ isDirNormCutFeasible_iff.mpr ⟨fun x hx ↦ by
        simp only [smul_dotProduct, smul_eq_mul, hπ]
        exact mul_le_mul_of_nonneg_left (hfQ x hx).le hα,
        by simp [dotProduct_smul, horth]⟩) hbdd
  · rintro ⟨z, hz⟩
    obtain ⟨k, pts, lam, hdual⟩ := (exists_isDirDualFeasible_iff_mem_of_convex hQ₂.convex).mpr hz
    exact ⟨|z|, by rintro _ ⟨cut, hcut, rfl⟩; exact dirNorm_weak_duality hcut hdual⟩

/-- **Strong duality for directional normalization**: for a compact convex polyhedron `Q₂` whose
line through `xHat` and `xCheck` meets `Q₂`, there exist primal and dual optima attaining
`sepObj xCheck cut = |zStar|`. -/
theorem dirNorm_strong_duality {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} (hQ₂ : Convex.IsCompactPolyhedron Q₂) {xHat xCheck : n → ℝ}
    (hline : ∃ z : ℝ, z • xHat + (1 - z) • xCheck ∈ Q₂) :
    ∃ (cut : Optimization.LinearCut n) (k : ℕ) (pts : Fin k → n → ℝ) (lam : Fin k → ℝ)
      (zStar : ℝ),
      IsDirNormCutFeasible Q₂ xHat xCheck cut ∧
      IsDirDualFeasible Q₂ xHat xCheck pts lam zStar ∧
      sepObj xCheck cut = |zStar| ∧
      (∀ cut', IsDirNormCutFeasible Q₂ xHat xCheck cut' →
        sepObj xCheck cut' ≤ sepObj xCheck cut) ∧
      (∀ (k' : ℕ) (pts' : Fin k' → n → ℝ) (lam' : Fin k' → ℝ) (z' : ℝ),
        IsDirDualFeasible Q₂ xHat xCheck pts' lam' z' → |zStar| ≤ |z'|) := by
  obtain ⟨k, pts, hpts, hQrange, -⟩ := exists_extremeEnum_of_isCompactPolyhedron hQ₂
  have hfeas : ∃ (lam₀ : Fin k → ℝ) (z₀ : ℝ), (∀ j, 0 ≤ lam₀ j) ∧
      ∑ j, lam₀ j • pts j = xCheck + z₀ • (xHat - xCheck) ∧ ∑ j, lam₀ j = 1 + z₀ * 0 := by
    obtain ⟨z₀, hz₀⟩ := hline
    have hmem : z₀ • xHat + (1 - z₀) • xCheck ∈ innerApprox pts := by
      rw [innerApprox_def, ← hQrange]; exact hz₀
    obtain ⟨lam₀, hcomb, hsum, hnn⟩ := mem_innerApprox_iff_exists_weights.mp hmem
    refine ⟨lam₀, z₀, hnn, ?_, by simpa using hsum⟩
    rw [← hcomb, smul_sub, sub_smul, one_smul]; abel
  obtain ⟨cut, lam, zStar, hvalid, habs, hnn, hcomb, hsum, heq⟩ :=
    absNorm_lp_strong_duality hpts hQrange hfeas
  have hcut_feas : IsDirNormCutFeasible Q₂ xHat xCheck cut :=
    isDirNormCutFeasible_iff.mpr ⟨hvalid, by simpa using habs⟩
  have hdual_feas : IsDirDualFeasible Q₂ xHat xCheck pts lam zStar :=
    isDirDualFeasible_iff.mpr ⟨hpts, hnn,
      by rw [hcomb, smul_sub, sub_smul, one_smul]; abel, by simpa using hsum⟩
  exact ⟨cut, k, pts, lam, zStar, hcut_feas, hdual_feas, heq,
    fun cut' hcut' ↦ (dirNorm_weak_duality hcut' hdual_feas).trans_eq heq.symm,
    fun k' pts' lam' z' hdual' ↦ heq ▸ dirNorm_weak_duality hcut_feas hdual'⟩

/-- **Boundary-segment characterization for directional normalization**: when `Q₂` is a compact
convex polyhedron with `xHat ∈ Q₂` and `xCheck ∉ Q₂`, every primal–dual optimal pair satisfies
`zStar ∈ (0, 1]`, `zStar • xHat + (1 - zStar) • xCheck ∈ frontier Q₂ ∩ segment ℝ xCheck xHat`,
`cut.coeff ⬝ᵥ xStar = cut.rhs`, `(xHat - xCheck) ⬝ᵥ cut.coeff = -1`, and
`sepObj xCheck cut = zStar > 0`. -/
theorem dirNorm_optimal_boundary_segment {n I : Type*} [Fintype n] [Fintype I]
    {Q₂ : Set (n → ℝ)} (hQ₂ : Convex.IsCompactPolyhedron Q₂)
    {xHat xCheck : n → ℝ} (hxHat : xHat ∈ Q₂) (hxCheck : xCheck ∉ Q₂)
    {cut : Optimization.LinearCut n} {pts : I → n → ℝ} {lam : I → ℝ} {zStar : ℝ}
    (hcut : IsDirNormCutFeasible Q₂ xHat xCheck cut)
    (hdual : IsDirDualFeasible Q₂ xHat xCheck pts lam zStar)
    (heq : sepObj xCheck cut = |zStar|) :
    zStar ∈ Set.Ioc (0 : ℝ) 1 ∧
    zStar • xHat + (1 - zStar) • xCheck ∈ frontier Q₂ ∩ segment ℝ xCheck xHat ∧
    cut.coeff ⬝ᵥ (zStar • xHat + (1 - zStar) • xCheck) = cut.rhs ∧
    (xHat - xCheck) ⬝ᵥ cut.coeff = -1 ∧
    sepObj xCheck cut = zStar ∧ 0 < zStar := by
  set xStar : n → ℝ := zStar • xHat + (1 - zStar) • xCheck
  have hxStar_Q₂ : xStar ∈ Q₂ := dirDual_point_mem_of_convex hQ₂.convex hdual
  have hz_pos : 0 < zStar := by
    by_contra hle; push Not at hle; have hden : 0 < 1 - zStar := by linarith
    have hxEq : (1 - zStar)⁻¹ • xStar + (-zStar / (1 - zStar)) • xHat = xCheck := by
      ext i; simp only [xStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; ring
    exact hxCheck (hxEq ▸ hQ₂.convex hxStar_Q₂ hxHat (inv_nonneg.mpr hden.le)
      (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne']; ring))
  have hz_le_one : zStar ≤ 1 := by
    have hle1 : sepObj xCheck cut ≤ |(1 : ℝ)| := dirNorm_weak_duality hcut
      (isDirDualFeasible_iff.mpr (by simp [hxHat]) :
        IsDirDualFeasible Q₂ xHat xCheck (fun _ : Fin 1 ↦ xHat) (fun _ ↦ 1) 1)
    rwa [heq, abs_of_pos hz_pos, abs_one] at hle1
  have hsep_eq : sepObj xCheck cut = zStar := by rw [heq, abs_of_pos hz_pos]
  obtain ⟨hvalid, habs⟩ := isDirNormCutFeasible_iff.mp hcut
  have hval_le : cut.coeff ⬝ᵥ xStar ≤ cut.rhs := hvalid xStar hxStar_Q₂
  have hident : cut.coeff ⬝ᵥ xStar - cut.rhs = zStar * (1 + (xHat - xCheck) ⬝ᵥ cut.coeff) := by
    have hobj : cut.coeff ⬝ᵥ xCheck - cut.rhs = zStar := by rwa [← sepObj_apply]
    simp only [xStar, dotProduct_add, dotProduct_smul, smul_eq_mul, sub_dotProduct,
      dotProduct_comm xHat, dotProduct_comm xCheck]; linarith
  have hprod_nn : 0 ≤ zStar * (1 + (xHat - xCheck) ⬝ᵥ cut.coeff) :=
    mul_nonneg hz_pos.le (by linarith [(abs_le.mp habs).1])
  have hact : cut.coeff ⬝ᵥ xStar = cut.rhs := by linarith
  have hdir : (xHat - xCheck) ⬝ᵥ cut.coeff = -1 := by
    linarith [(mul_eq_zero.mp (by linarith : zStar * (1 + (xHat - xCheck) ⬝ᵥ cut.coeff) = 0)
      ).resolve_left hz_pos.ne']
  have hxStar_fr : xStar ∈ frontier Q₂ := by
    rw [frontier, hQ₂.isClosed.closure_eq]; refine ⟨hxStar_Q₂, fun hxint ↦ ?_⟩
    have hcont : Continuous (fun t : ℝ ↦ xStar + t • (xCheck - xHat)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ xStar + t • (xCheck - xHat)) (𝓝[>] (0 : ℝ)) (𝓝 xStar) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hxint))).exists
    have hgt : cut.coeff ⬝ᵥ (xStar + t • (xCheck - xHat)) = cut.rhs + t := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hact,
        show cut.coeff ⬝ᵥ (xCheck - xHat) = -((xHat - xCheck) ⬝ᵥ cut.coeff) by
          rw [dotProduct_sub, sub_dotProduct, dotProduct_comm xHat, dotProduct_comm xCheck]; ring,
        hdir]; ring
    linarith [hvalid _ ht_mem, Set.mem_Ioi.mp ht_pos]
  exact ⟨⟨hz_pos, hz_le_one⟩,
    ⟨hxStar_fr, ⟨1 - zStar, zStar, sub_nonneg.mpr hz_le_one, hz_pos.le, sub_add_cancel 1 zStar,
      add_comm _ _⟩⟩, hact, hdir, hsep_eq, hz_pos⟩

/-- **Unbounded optimal cut set under an orthogonal valid cut**: adding nonnegative multiples of
a nonzero orthogonal valid cut `πPerp` through `xHat` preserves optimality and objective value
while sending the Euclidean norm of the cut normal to `+∞`. -/
theorem dirNorm_unbounded_optimal_set_of_orth_valid {n : Type*} [Fintype n]
    {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ} {cut : Optimization.LinearCut n} {πPerp : n → ℝ}
    (hcut_feas : IsDirNormCutFeasible Q₂ xHat xCheck cut)
    (hcut_opt : ∀ cut', IsDirNormCutFeasible Q₂ xHat xCheck cut' →
      sepObj xCheck cut' ≤ sepObj xCheck cut)
    (hact : cut.coeff ⬝ᵥ xHat = cut.rhs) (hπ_ne : πPerp ≠ 0)
    (hπ_orth : (xCheck - xHat) ⬝ᵥ πPerp = 0)
    (hπ_valid : ∀ x ∈ Q₂, πPerp ⬝ᵥ x ≤ πPerp ⬝ᵥ xHat) :
    (∀ α : ℝ, 0 ≤ α →
      let cutα : Optimization.LinearCut n :=
        ⟨cut.coeff + α • πPerp, (cut.coeff + α • πPerp) ⬝ᵥ xHat⟩
      IsDirNormCutFeasible Q₂ xHat xCheck cutα ∧ sepObj xCheck cutα = sepObj xCheck cut ∧
      ∀ cut', IsDirNormCutFeasible Q₂ xHat xCheck cut' →
        sepObj xCheck cut' ≤ sepObj xCheck cutα) ∧
    Filter.Tendsto (fun α : ℝ ↦ ‖WithLp.toLp 2 (cut.coeff + α • πPerp)‖)
      Filter.atTop Filter.atTop := by
  obtain ⟨hvalid, habs⟩ := isDirNormCutFeasible_iff.mp hcut_feas
  have hπ_orth' : (xHat - xCheck) ⬝ᵥ πPerp = 0 := by
    rw [show xHat - xCheck = -(xCheck - xHat) by abel, neg_dotProduct, hπ_orth, neg_zero]
  constructor
  · intro α hα; dsimp only
    let cutα : Optimization.LinearCut n :=
      ⟨cut.coeff + α • πPerp, (cut.coeff + α • πPerp) ⬝ᵥ xHat⟩
    have hfeas : IsDirNormCutFeasible Q₂ xHat xCheck cutα := isDirNormCutFeasible_iff.mpr
      ⟨fun x hx ↦ by
        simp only [cutα, add_dotProduct, smul_dotProduct, smul_eq_mul, hact]
        exact add_le_add (hvalid x hx) (mul_le_mul_of_nonneg_left (hπ_valid x hx) hα),
       by simpa [cutα, dotProduct_add, dotProduct_smul, hπ_orth'] using habs⟩
    have hobj : sepObj xCheck cutα = sepObj xCheck cut := by
      rw [sepObj_apply, sepObj_apply]
      simp only [cutα, add_dotProduct, smul_dotProduct, smul_eq_mul, hact]
      have h0 : πPerp ⬝ᵥ xCheck - πPerp ⬝ᵥ xHat = 0 := by
        rw [← dotProduct_sub, dotProduct_comm, hπ_orth]
      linarith [mul_eq_zero_of_right α h0]
    exact ⟨hfeas, hobj, fun cut' hcut' ↦ hobj.symm ▸ hcut_opt cut' hcut'⟩
  · let u : EuclideanSpace ℝ n := WithLp.toLp 2 cut.coeff
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 πPerp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hπ_ne (congrArg WithLp.ofLp hv0)
    have hlin : Filter.Tendsto (fun α : ℝ ↦ α * ‖v‖ - ‖u‖) Filter.atTop Filter.atTop :=
      (Filter.tendsto_id.atTop_mul_const hv_pos).atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with α hα
    have htri := norm_sub_le (u + α • v) u
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα] at htri
    change α * ‖v‖ - ‖u‖ ≤ ‖u + α • v‖; linarith

/-- **Concrete two-dimensional hexagon witness for an unbounded optimal cut set**: on
`conv{(2,1), (4,1), (4,4), (2,4), (1,3), (1,2)}` with `xHat = (4, 1)` and `xCheck = (6, 2)`,
the line meets `Q₂` only at `xHat`, `(2/3, -1/3) ⬝ᵥ x ≤ 7/3` is optimal with value `1`, and adding
multiples of its orthogonal projection `πPerp` onto `(xCheck - xHat)⊥` gives an unbounded ray. -/
theorem exists_dirNorm_unbounded_optimal_hexagon_fin2 :
    ∃ (Q₂ : Set (Fin 2 → ℝ)) (xHat xCheck : Fin 2 → ℝ)
      (cut : Optimization.LinearCut (Fin 2)) (πPerp : Fin 2 → ℝ),
      Convex.IsCompactPolyhedron Q₂ ∧ xHat ∈ Q₂.extremePoints ℝ ∧ xCheck ∉ Q₂ ∧
      (∀ z : ℝ, z • xHat + (1 - z) • xCheck ∈ Q₂ ↔ z = 1) ∧ πPerp ≠ 0 ∧
      πPerp = cut.coeff -
        ((cut.coeff ⬝ᵥ (xCheck - xHat)) / ((xCheck - xHat) ⬝ᵥ (xCheck - xHat))) •
          (xCheck - xHat) ∧
      (∀ α : ℝ, 0 ≤ α →
        let cutα : Optimization.LinearCut (Fin 2) :=
          ⟨cut.coeff + α • πPerp, (cut.coeff + α • πPerp) ⬝ᵥ xHat⟩
        IsDirNormCutFeasible Q₂ xHat xCheck cutα ∧ sepObj xCheck cutα = 1 ∧
        ∀ cut', IsDirNormCutFeasible Q₂ xHat xCheck cut' → sepObj xCheck cut' ≤ 1) ∧
      Filter.Tendsto (fun α : ℝ ↦ ‖WithLp.toLp 2 (cut.coeff + α • πPerp)‖)
        Filter.atTop Filter.atTop := by
  let V : Finset (Fin 2 → ℝ) := {![2, 1], ![4, 1], ![4, 4], ![2, 4], ![1, 3], ![1, 2]}
  let Q₂ : Set (Fin 2 → ℝ) := convexHull ℝ (V : Set (Fin 2 → ℝ))
  let xHat : Fin 2 → ℝ := ![4, 1]; let xCheck : Fin 2 → ℝ := ![6, 2]
  let cut : Optimization.LinearCut (Fin 2) := ⟨![(2 : ℝ) / 3, -(1 : ℝ) / 3], (7 : ℝ) / 3⟩
  let πPerp : Fin 2 → ℝ := ![(4 : ℝ) / 15, -(8 : ℝ) / 15]
  have hxHat_Q₂ : xHat ∈ Q₂ := subset_convexHull ℝ (V : Set (Fin 2 → ℝ)) (by simp [V, xHat])
  have hV_chk (a : Fin 2 → ℝ) (β : ℝ)
      (h : ∀ v, (v = ![2, 1] ∨ v = ![4, 1] ∨ v = ![4, 4] ∨ v = ![2, 4] ∨
        v = ![1, 3] ∨ v = ![1, 2]) → a ⬝ᵥ v ≤ β) : ∀ x ∈ Q₂, a ⬝ᵥ x ≤ β :=
    Optimization.LinearCut.validFor_iff.mp
      (Optimization.LinearCut.validFor_iff.mpr (fun v hv ↦ h v (by
        simpa only [V, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hv)) :
          (⟨a, β⟩ : Optimization.LinearCut (Fin 2)).ValidFor (V : Set _)).convexHull
  have hx0_le : ∀ x ∈ Q₂, x 0 ≤ 4 := fun x hx ↦ by
    simpa [dotProduct, Fin.sum_univ_two] using hV_chk ![1, 0] 4
      (by rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) x hx
  have hx1_ge : ∀ x ∈ Q₂, 1 ≤ x 1 := fun x hx ↦ by
    have := hV_chk ![0, -1] (-1)
      (by rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) x hx
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  have hπ_valid : ∀ x ∈ Q₂, πPerp ⬝ᵥ x ≤ πPerp ⬝ᵥ xHat := hV_chk πPerp (πPerp ⬝ᵥ xHat) <| by
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [πPerp, xHat, dotProduct, Fin.sum_univ_two]
  have hcut_feas : IsDirNormCutFeasible Q₂ xHat xCheck cut :=
    isDirNormCutFeasible_iff.mpr ⟨hV_chk cut.coeff cut.rhs <| by
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num [cut, dotProduct, Fin.sum_univ_two],
      by norm_num [cut, xHat, xCheck, dotProduct, Fin.sum_univ_two]⟩
  have hcut_obj : sepObj xCheck cut = 1 := by
    rw [sepObj_apply]; norm_num [cut, xCheck, dotProduct, Fin.sum_univ_two]
  have hcut_opt : ∀ cut', IsDirNormCutFeasible Q₂ xHat xCheck cut' →
      sepObj xCheck cut' ≤ sepObj xCheck cut := fun cut' hcut' ↦ by
    have hle := dirNorm_weak_duality hcut' (isDirDualFeasible_iff.mpr (by simp [hxHat_Q₂]) :
      IsDirDualFeasible Q₂ xHat xCheck (fun _ : Fin 1 ↦ xHat) (fun _ ↦ 1) 1)
    rw [abs_one] at hle; linarith
  have hπ_ne : πPerp ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [πPerp] at this
  obtain ⟨hray, htend⟩ := dirNorm_unbounded_optimal_set_of_orth_valid hcut_feas hcut_opt
    (by norm_num [cut, xHat, dotProduct, Fin.sum_univ_two]) hπ_ne
    (by norm_num [πPerp, xHat, xCheck, dotProduct, Fin.sum_univ_two]) hπ_valid
  refine ⟨Q₂, xHat, xCheck, cut, πPerp,
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨xHat, hxHat_Q₂⟩, ⟨V, rfl⟩⟩,
    ⟨hxHat_Q₂, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ by
      have hc0 := congrFun hcomb 0; have hc1 := congrFun hcomb 1
      simp only [xHat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      ext i; fin_cases i
      · change y₁ 0 = 4; nlinarith [hx0_le y₁ hy₁, hx0_le y₂ hy₂]
      · change y₁ 1 = 1; nlinarith [hx1_ge y₁ hy₁, hx1_ge y₂ hy₂]⟩,
    fun h ↦ by have := hx0_le xCheck h; norm_num [xCheck] at this,
    fun z ↦ ⟨fun hz ↦ by
      have h0 := hx0_le _ hz; have h1 := hx1_ge _ hz
      simp only [xHat, xCheck, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; linarith,
      by rintro rfl; simpa using hxHat_Q₂⟩,
    hπ_ne,
    by ext i; fin_cases i <;> norm_num [πPerp, cut, xHat, xCheck, dotProduct, Fin.sum_univ_two],
    fun α hα ↦ by
      obtain ⟨hfeas, hobj, hopt⟩ := hray α hα
      exact ⟨hfeas, hobj.trans hcut_obj,
        fun cut' hcut' ↦ (hopt cut' hcut').trans_eq (hobj.trans hcut_obj)⟩, htend⟩

end DirectionalNormalization

end Papers.arxiv_2303_15573
