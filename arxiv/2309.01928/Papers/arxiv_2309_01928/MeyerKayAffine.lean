module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2309_01928.MaxEntropyDynamics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Appendix 3: Meyer–Kay Extension, Null-Vector Avoidance, and $T_t$ vs. $F_t$ (`arXiv:2309.01928v3`)

This module formalizes Appendix 3 of László E. Szabó, Márton Gömöri, and Zalán Gyenis,
*Questionable and Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v3`):

1. **Meyer–Kay Theorem 4 (general real vector spaces)**:
   Any map `f : V → W` preserving convex combinations on a convex set `K ⊆ V`
   (`PreservesConvexComboOn K f`) extends to an affine map `A : V →ᵃ[ℝ] W` on `V`
   (`exists_affineMap_eqOn_of_preserves_convexCombo`), uniquely determined on `affineSpan ℝ K`
   (`affineMap_eqOn_affineSpan_of_eqOn`).
2. **Characterization of linear extendability ((a) + (d) without Hardy's (b)–(c))**:
   On a convex set `K ⊆ V`, `f` extends to a linear map `L : V →ₗ[ℝ] W` on `K` iff `f`
   satisfies **(a)** (`PreservesConvexComboOn K f`) and **(d)** admits an affine extension
   preserving `0` (`exists_linearMap_eqOn_iff_preserves_convexCombo_and_map_zero`). Moreover,
   whenever `0 ∉ affineSpan ℝ K`, **(a)** alone suffices for linear extension
   (`exists_linearMap_eqOn_of_preserves_convexCombo_of_notMem_affineSpan`).
3. **Null-vector avoidance for operational state polytopes**:
   For every setup $S$ with $N \ge 1$, $0 \notin \mathrm{aff}(\varphi(M, S))$
   (`zero_notMem_affineSpan_phiPolytope`, `zero_notMem_affineSpan_of_subset_phiPolytope`),
   so **(a)** alone yields linear extendability on any convex $\varPhi \subseteq \varphi(M, S)$
   (`exists_linearMap_eqOn_of_subset_phiPolytope`).
4. **Composed preparation dynamics $T_t$ vs. $F_t$**:
   `composedMixtureFlow`, `composedMixtureFlow_mem_phiPolytope`,
   `composedMixtureFlow_two_midpoint_ne_movingDiskStateFlow`,
   `not_exists_affineMap_eqOn_movingDiskStateFlow`, `not_exists_linearMap_eqOn_movingDiskStateFlow`,
   and explicit $t = 2$ bounds verifying $T_2(\vec{Z}_{\mathrm{mix}}) \approx (0.33, 0.67, 0)$ vs.
   $F_2(\frac{1}{2}\vec{Z}_1 + \frac{1}{2}\vec{Z}_2) \approx (0.27, 0.73, 0)$.

## Formalization Notes

None in Appendix 3.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

/-! ### 1. Meyer–Kay Theorem 4 and Linearization Conditions (a) & (d) -/

/-- Condition **(a)** (Appendix 3): a map $f : V \to W$ preserves binary convex combinations on a
subset $K \subseteq V$. -/
def PreservesConvexComboOn {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (K : Set V) (f : V → W) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) = a • f x + b • f y

lemma PreservesConvexComboOn_def {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (K : Set V) (f : V → W) :
    PreservesConvexComboOn K f ↔
      ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) = a • f x + b • f y := Iff.rfl

private lemma preservesConvexCombo_smul_Icc {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {K : Set V} {g : V → W} (h0 : 0 ∈ K) (hg0 : g 0 = 0)
    (hg : PreservesConvexComboOn K g) {v : V} (hv : v ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    g (t • v) = t • g v := by
  have h := hg hv h0 ht0 (sub_nonneg.2 ht1) (add_sub_cancel t 1)
  simpa [hg0] using h

private lemma cone_smul_unique {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {K : Set V} {g : V → W} (h0 : 0 ∈ K) (hg0 : g 0 = 0)
    (hg : PreservesConvexComboOn K g) {t₁ t₂ : ℝ} {v₁ v₂ : V} (ht₁ : 0 ≤ t₁) (hv₁ : v₁ ∈ K)
    (ht₂ : 0 ≤ t₂) (hv₂ : v₂ ∈ K) (heq : t₁ • v₁ = t₂ • v₂) :
    t₁ • g v₁ = t₂ • g v₂ := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos <;>
    rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · simp
  · rw [zero_smul] at heq
    have hv₂0 : v₂ = 0 := by
      have h1 : t₂⁻¹ • (t₂ • v₂) = t₂⁻¹ • (0 : V) := congrArg (t₂⁻¹ • ·) heq.symm
      simpa [inv_smul_smul₀ ht₂_pos.ne'] using h1
    rw [hv₂0, hg0, smul_zero, zero_smul]
  · rw [zero_smul] at heq
    have hv₁0 : v₁ = 0 := by
      have h1 : t₁⁻¹ • (t₁ • v₁) = t₁⁻¹ • (0 : V) := congrArg (t₁⁻¹ • ·) heq
      simpa [inv_smul_smul₀ ht₁_pos.ne'] using h1
    rw [hv₁0, hg0, smul_zero, zero_smul]
  · let M : ℝ := t₁ + t₂
    have hM_pos : 0 < M := add_pos ht₁_pos ht₂_pos
    have ha₁_0 : 0 ≤ t₁ / M := div_nonneg ht₁ hM_pos.le
    have ha₁_1 : t₁ / M ≤ 1 := (div_le_one hM_pos).2 (by dsimp [M]; linarith)
    have ha₂_0 : 0 ≤ t₂ / M := div_nonneg ht₂ hM_pos.le
    have ha₂_1 : t₂ / M ≤ 1 := (div_le_one hM_pos).2 (by dsimp [M]; linarith)
    have hsmul_v : (t₁ / M) • v₁ = (t₂ / M) • v₂ := by
      calc
        (t₁ / M) • v₁ = M⁻¹ • (t₁ • v₁) := by rw [div_eq_inv_mul, mul_smul]
        _ = M⁻¹ • (t₂ • v₂) := by rw [heq]
        _ = (t₂ / M) • v₂ := by rw [← mul_smul, ← div_eq_inv_mul]
    have hg_eq : (t₁ / M) • g v₁ = (t₂ / M) • g v₂ := by
      calc
        (t₁ / M) • g v₁ = g ((t₁ / M) • v₁) :=
          (preservesConvexCombo_smul_Icc h0 hg0 hg hv₁ ha₁_0 ha₁_1).symm
        _ = g ((t₂ / M) • v₂) := by rw [hsmul_v]
        _ = (t₂ / M) • g v₂ := preservesConvexCombo_smul_Icc h0 hg0 hg hv₂ ha₂_0 ha₂_1
    calc
      t₁ • g v₁ = M • ((t₁ / M) • g v₁) := by
        rw [← mul_smul, mul_div_cancel₀ _ hM_pos.ne']
      _ = M • ((t₂ / M) • g v₂) := by rw [hg_eq]
      _ = t₂ • g v₂ := by rw [← mul_smul, mul_div_cancel₀ _ hM_pos.ne']

/-- **Meyer–Kay Theorem 4** (Appendix 3): Any map $f : V \to W$ preserving convex combinations on a
convex set $K \subseteq V$ extends to an affine map $A : V \to^a W$ on all of $V$. -/
theorem exists_affineMap_eqOn_of_preserves_convexCombo {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {K : Set V} (hK : Convex ℝ K) {f : V → W}
    (hf : PreservesConvexComboOn K f) :
    ∃ A : V →ᵃ[ℝ] W, Set.EqOn f A K := by
  classical
  by_cases hK_ne : K.Nonempty
  · rcases hK_ne with ⟨x₀, hx₀⟩
    let K₀ : Set V := (fun x ↦ x - x₀) '' K
    have h0K₀ : (0 : V) ∈ K₀ := ⟨x₀, hx₀, sub_self x₀⟩
    have hK₀_conv : Convex ℝ K₀ := by
      intro _ hx _ hy a b ha hb hab
      rcases hx with ⟨x, hx, rfl⟩
      rcases hy with ⟨y, hy, rfl⟩
      refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
      change (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀)
      calc
        (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    let g : V → W := fun v ↦ f (x₀ + v) - f x₀
    have hg0 : g 0 = 0 := by simp [g]
    have hg_pres : PreservesConvexComboOn K₀ g := by
      intro _ _ hx hy a b ha hb hab
      rcases hx with ⟨x, hx, rfl⟩
      rcases hy with ⟨y, hy, rfl⟩
      have harg : x₀ + (a • (x - x₀) + b • (y - x₀)) = a • x + b • y := by
        calc
          x₀ + (a • (x - x₀) + b • (y - x₀)) =
              (a + b) • x₀ + (a • (x - x₀) + b • (y - x₀)) := by
            rw [hab, one_smul]
          _ = a • x + b • y := by module
      simp only [g, add_sub_cancel, harg, hf hx hy ha hb hab]
      calc
        a • f x + b • f y - f x₀ = a • f x + b • f y - (a + b) • f x₀ := by rw [hab, one_smul]
        _ = a • (f x - f x₀) + b • (f y - f x₀) := by module
    let C : Set V := { u | ∃ (t : ℝ) (v : V), 0 ≤ t ∧ v ∈ K₀ ∧ u = t • v }
    have h0C : (0 : V) ∈ C := ⟨0, 0, le_rfl, h0K₀, (zero_smul ℝ _).symm⟩
    let coneExt : V → W := fun u ↦
      if hu : u ∈ C then
        (Classical.choose hu) • g (Classical.choose (Classical.choose_spec hu))
      else 0
    have coneExt_eq : ∀ {t : ℝ} {v : V}, 0 ≤ t → v ∈ K₀ → coneExt (t • v) = t • g v := by
      intro t v ht hv
      have hu : t • v ∈ C := ⟨t, v, ht, hv, rfl⟩
      simp only [coneExt, hu, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec hu)
      exact cone_smul_unique h0K₀ hg0 hg_pres hspec.1 hspec.2.1 ht hv hspec.2.2.symm
    have cone_smul : ∀ {u : V} {c : ℝ},
        u ∈ C → 0 ≤ c → c • u ∈ C ∧ coneExt (c • u) = c • coneExt u := by
      rintro u c ⟨t, v, ht, hv, rfl⟩ hc
      refine ⟨⟨c * t, v, mul_nonneg hc ht, hv, (mul_smul c t v).symm⟩, ?_⟩
      rw [← mul_smul, coneExt_eq (mul_nonneg hc ht) hv, coneExt_eq ht hv, mul_smul]
    have cone_add : ∀ {u₁ u₂ : V}, u₁ ∈ C → u₂ ∈ C →
        u₁ + u₂ ∈ C ∧ coneExt (u₁ + u₂) = coneExt u₁ + coneExt u₂ := by
      rintro u₁ u₂ ⟨t₁, v₁, ht₁, hv₁, rfl⟩ ⟨t₂, v₂, ht₂, hv₂, rfl⟩
      by_cases hs0 : t₁ + t₂ = 0
      · have h1 : t₁ = 0 := by linarith
        have h2 : t₂ = 0 := by linarith
        subst h1; subst h2
        simp only [zero_smul, add_zero]
        refine ⟨h0C, ?_⟩
        rw [← zero_smul ℝ (0 : V), coneExt_eq le_rfl h0K₀]; simp
      · have hs_pos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm hs0)
        let s : ℝ := t₁ + t₂
        let w : V := (t₁ / s) • v₁ + (t₂ / s) • v₂
        have hw_mem : w ∈ K₀ := hK₀_conv hv₁ hv₂ (div_nonneg ht₁ hs_pos.le)
          (div_nonneg ht₂ hs_pos.le) (by dsimp [s]; field_simp [hs_pos.ne'])
        have hsum_eq : t₁ • v₁ + t₂ • v₂ = s • w := by
          calc
            t₁ • v₁ + t₂ • v₂ = ((t₁ + t₂) * (t₁ / (t₁ + t₂))) • v₁ +
                ((t₁ + t₂) * (t₂ / (t₁ + t₂))) • v₂ := by
              rw [mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
            _ = (t₁ + t₂) • ((t₁ / (t₁ + t₂)) • v₁ + (t₂ / (t₁ + t₂)) • v₂) := by
              rw [smul_add, mul_smul, mul_smul]
        refine ⟨⟨s, w, hs_pos.le, hw_mem, hsum_eq⟩, ?_⟩
        rw [hsum_eq, coneExt_eq hs_pos.le hw_mem, coneExt_eq ht₁ hv₁, coneExt_eq ht₂ hv₂]
        rw [hg_pres hv₁ hv₂ (div_nonneg ht₁ hs_pos.le) (div_nonneg ht₂ hs_pos.le)
          (by field_simp [hs_pos.ne'])]
        rw [smul_add, ← mul_smul, ← mul_smul,
          mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
    let W₀ : Submodule ℝ V :=
      { carrier := { x | ∃ u ∈ C, ∃ v ∈ C, x = u - v }
        zero_mem' := ⟨0, h0C, 0, h0C, (sub_zero 0).symm⟩
        add_mem' := by
          rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
          refine ⟨u₁ + u₂, (cone_add hu₁ hu₂).1, v₁ + v₂, (cone_add hv₁ hv₂).1, ?_⟩
          abel
        smul_mem' := by
          rintro r _ ⟨u, hu, v, hv, rfl⟩
          rcases le_or_gt 0 r with hr | hr
          · refine ⟨r • u, (cone_smul hu hr).1, r • v, (cone_smul hv hr).1, ?_⟩
            rw [smul_sub]
          · have hnr : 0 ≤ -r := by linarith
            refine ⟨(-r) • v, (cone_smul hv hnr).1, (-r) • u, (cone_smul hu hnr).1, ?_⟩
            module }
    have φ_unique : ∀ {u₁ v₁ u₂ v₂ : V}, u₁ ∈ C → v₁ ∈ C → u₂ ∈ C → v₂ ∈ C →
        u₁ - v₁ = u₂ - v₂ → coneExt u₁ - coneExt v₁ = coneExt u₂ - coneExt v₂ := by
      intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ heq
      have hsum : u₁ + v₂ = u₂ + v₁ := by
        calc
          u₁ + v₂ = (u₁ - v₁) + (v₁ + v₂) := by abel
          _ = (u₂ - v₂) + (v₁ + v₂) := by rw [heq]
          _ = u₂ + v₁ := by abel
      have h12 := (cone_add hu₁ hv₂).2
      have h21 := (cone_add hu₂ hv₁).2
      rw [hsum, h21] at h12
      calc
        coneExt u₁ - coneExt v₁ = (coneExt u₁ + coneExt v₂) - (coneExt v₁ + coneExt v₂) := by abel
        _ = (coneExt u₂ + coneExt v₁) - (coneExt v₁ + coneExt v₂) := by rw [h12]
        _ = coneExt u₂ - coneExt v₂ := by abel
    let φ_fun : W₀ → W := fun x ↦
      coneExt (Classical.choose x.2) - coneExt (Classical.choose (Classical.choose_spec x.2).2)
    have φ_eq : ∀ {x : W₀} {u v : V}, u ∈ C → v ∈ C → (x : V) = u - v →
        φ_fun x = coneExt u - coneExt v := by
      intro x u v hu hv hx
      have hspec1 := Classical.choose_spec x.2
      have hspec2 := Classical.choose_spec hspec1.2
      exact φ_unique hspec1.1 hspec2.1 hu hv (hspec2.2.symm.trans hx)
    let φ : W₀ →ₗ[ℝ] W :=
      { toFun := φ_fun
        map_add' := by
          intro x y
          rcases x.2 with ⟨u₁, hu₁, v₁, hv₁, hx⟩
          rcases y.2 with ⟨u₂, hu₂, v₂, hv₂, hy⟩
          have hadd : ((x + y : W₀) : V) = (u₁ + u₂) - (v₁ + v₂) := by
            change (x : V) + (y : V) = _; rw [hx, hy]; abel
          rw [φ_eq (cone_add hu₁ hu₂).1 (cone_add hv₁ hv₂).1 hadd,
            φ_eq hu₁ hv₁ hx, φ_eq hu₂ hv₂ hy,
            (cone_add hu₁ hu₂).2, (cone_add hv₁ hv₂).2]
          abel
        map_smul' := by
          intro r x
          rcases x.2 with ⟨u, hu, v, hv, hx⟩
          rw [RingHom.id_apply, φ_eq hu hv hx]
          rcases le_or_gt 0 r with hr | hr
          · have hsmul : ((r • x : W₀) : V) = r • u - r • v := by
              change r • (x : V) = _; rw [hx, smul_sub]
            rw [φ_eq (cone_smul hu hr).1 (cone_smul hv hr).1 hsmul,
              (cone_smul hu hr).2, (cone_smul hv hr).2, smul_sub]
          · have hnr : 0 ≤ -r := by linarith
            have hsmul : ((r • x : W₀) : V) = (-r) • v - (-r) • u := by
              change r • (x : V) = _; rw [hx]; module
            rw [φ_eq (cone_smul hv hnr).1 (cone_smul hu hnr).1 hsmul,
              (cone_smul hv hnr).2, (cone_smul hu hnr).2]
            module }
    obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl W₀
    let T : V →ₗ[ℝ] W := φ.comp (W₀.projectionOnto Q hPQ)
    let A : V →ᵃ[ℝ] W :=
      { toFun := fun x ↦ T (x - x₀) + f x₀
        linear := T
        map_vadd' := fun p v ↦ by
          rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add, add_assoc] }
    refine ⟨A, fun x hx ↦ ?_⟩
    have hx_W₀ : x - x₀ ∈ W₀ :=
      ⟨x - x₀, ⟨1, x - x₀, zero_le_one, ⟨x, hx, rfl⟩, (one_smul ℝ _).symm⟩,
        0, h0C, (sub_zero _).symm⟩
    have hT : T (x - x₀) = coneExt (x - x₀) - coneExt 0 := by
      dsimp only [T, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_of_mem_left hPQ hx_W₀]
      exact φ_eq ⟨1, x - x₀, zero_le_one, ⟨x, hx, rfl⟩, (one_smul ℝ _).symm⟩ h0C (sub_zero _).symm
    have hc1 : coneExt (x - x₀) = g (x - x₀) := by
      simpa using coneExt_eq zero_le_one ⟨x, hx, rfl⟩
    have hc0 : coneExt 0 = 0 := by
      simpa using coneExt_eq le_rfl h0K₀
    change f x = T (x - x₀) + f x₀
    rw [hT, hc1, hc0, sub_zero]
    dsimp only [g]
    rw [add_sub_cancel, sub_add_cancel]
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact ⟨AffineMap.const ℝ V (0 : W), Set.eqOn_empty _ _⟩

/-- Two affine extensions agreeing on $K$ agree on the entire affine span `affineSpan ℝ K`
(Appendix 3). -/
theorem affineMap_eqOn_affineSpan_of_eqOn {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {K : Set V} {A₁ A₂ : V →ᵃ[ℝ] W}
    (h₁ : Set.EqOn A₁ A₂ K) :
    Set.EqOn A₁ A₂ (affineSpan ℝ K) :=
  AffineMap.eqOn_affineSpan h₁

/-- **Appendix 3 characterization (conditions (a) + (d) iff linear)**: On a convex set
$K \subseteq V$, a map $f : V \to W$ agrees on $K$ with a linear map $L : V \to_l W$ if and only if
$f$ satisfies **(a)** (`PreservesConvexComboOn K f`) and **(d)** admits an affine extension
$A : V \to^a W$ mapping $0 \mapsto 0$. -/
theorem exists_linearMap_eqOn_iff_preserves_convexCombo_and_map_zero {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {K : Set V} (hK : Convex ℝ K) (f : V → W) :
    (∃ L : V →ₗ[ℝ] W, Set.EqOn f L K) ↔
      PreservesConvexComboOn K f ∧ ∃ A : V →ᵃ[ℝ] W, Set.EqOn f A K ∧ A 0 = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun x y hx hy a b ha hb hab ↦ ?_, L.toAffineMap, hL, map_zero L⟩
    rw [hL (hK hx hy ha hb hab), hL hx, hL hy, map_add, map_smul, map_smul]
  · rintro ⟨_, A, hA, hA0⟩
    refine ⟨A.linear, fun x hx ↦ ?_⟩
    calc
      f x = A x := hA hx
      _ = A (x +ᵥ (0 : V)) := by simp
      _ = A.linear x +ᵥ A 0 := AffineMap.map_vadd A 0 x
      _ = A.linear x := by rw [hA0, vadd_eq_add, add_zero]

/-- **Appendix 3 null-avoidance linearization**: If $K \subseteq V$ is convex,
$0 \notin \mathrm{aff}(K)$, and $f : V \to W$ satisfies **(a)** (`PreservesConvexComboOn K f`),
then $f$ extends to a linear map $L : V \to_l W$ agreeing with $f$ on $K$ (without requiring
$0 \in K$). -/
theorem exists_linearMap_eqOn_of_preserves_convexCombo_of_notMem_affineSpan {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {K : Set V} (hK : Convex ℝ K) {f : V → W} (hf : PreservesConvexComboOn K f)
    (h0 : (0 : V) ∉ affineSpan ℝ K) :
    ∃ L : V →ₗ[ℝ] W, Set.EqOn f L K := by
  classical
  by_cases hK_ne : K.Nonempty
  · rcases hK_ne with ⟨x₀, hx₀⟩
    obtain ⟨A, hA⟩ := exists_affineMap_eqOn_of_preserves_convexCombo hK hf
    let S : AffineSubspace ℝ V := affineSpan ℝ K
    let D : Submodule ℝ V := S.direction
    have hx₀S : x₀ ∈ S := subset_affineSpan ℝ K hx₀
    have hx₀D : x₀ ∉ D := by
      intro hmem
      apply h0
      have hv : (-x₀) +ᵥ x₀ ∈ S :=
        (AffineSubspace.vadd_mem_iff_mem_direction (-x₀) hx₀S).2 (D.neg_mem hmem)
      simpa [vadd_eq_add] using hv
    let q₀ : V ⧸ D := D.mkQ x₀
    have hq₀ : q₀ ≠ 0 := by
      intro h
      change D.mkQ x₀ = 0 at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      exact hx₀D h
    obtain ⟨Q₂, hQ⟩ := Submodule.exists_isCompl (ℝ ∙ q₀)
    let α : V →ₗ[ℝ] ℝ :=
      ((LinearEquiv.coord ℝ (V ⧸ D) q₀ hq₀).toLinearMap.comp
        ((ℝ ∙ q₀).projectionOnto Q₂ hQ)).comp D.mkQ
    have hα_x₀ : α x₀ = 1 := by
      dsimp only [α, LinearMap.comp_apply]
      change (LinearEquiv.coord ℝ (V ⧸ D) q₀ hq₀)
        (((ℝ ∙ q₀).projectionOnto Q₂ hQ) q₀) = 1
      rw [Submodule.projectionOnto_apply_of_mem_left hQ (Submodule.mem_span_singleton_self q₀)]
      exact LinearEquiv.coord_self ℝ (V ⧸ D) q₀ hq₀
    have hα_D : ∀ v ∈ D, α v = 0 := by
      intro v hv
      dsimp only [α, LinearMap.comp_apply]
      have hmk : D.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero D).2 hv
      rw [hmk, map_zero, map_zero]
    let L : V →ₗ[ℝ] W := A.linear + α.smulRight (A 0)
    refine ⟨L, fun x hx ↦ ?_⟩
    have hx_sub_D : x - x₀ ∈ D := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) hx₀S
    have hα_x : α x = 1 := by
      have hsub0 : α (x - x₀) = 0 := hα_D (x - x₀) hx_sub_D
      rw [map_sub, hα_x₀, sub_eq_zero] at hsub0
      exact hsub0
    calc
      f x = A x := hA hx
      _ = A (x +ᵥ (0 : V)) := by simp
      _ = A.linear x +ᵥ A 0 := AffineMap.map_vadd A 0 x
      _ = A.linear x + α x • A 0 := by rw [vadd_eq_add, hα_x, one_smul]
      _ = L x := rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact ⟨0, Set.eqOn_empty _ _⟩

/-! ### 2. Null-Vector Avoidance for Operational State Polytopes -/

/-- For every operational setup $S$ with $N \ge 1$, the zero vector lies outside the affine span of
$\varphi(M, S)$: $0 \notin \mathrm{aff}(\varphi(M, S))$ (Appendix 3). -/
theorem zero_notMem_affineSpan_phiPolytope {S : OperationalSetup} (hm : 0 < S.numMeas) :
    (0 : S.StateVec) ∉ affineSpan ℝ S.phiPolytope := by
  intro h0
  let r₀ : Fin S.numMeas := ⟨0, hm⟩
  let ψ : S.StateVec →ₗ[ℝ] ℝ :=
    { toFun := fun Z ↦ ∑ i : Fin (S.numOutcomes r₀), Z (Sum.inl ⟨r₀, i⟩)
      map_add' := fun Z₁ Z₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c Z ↦ by simp [Finset.mul_sum] }
  have h_eqOn : Set.EqOn ψ.toAffineMap (AffineMap.const ℝ S.StateVec 1) S.phiPolytope := by
    intro Z hZ
    exact (OperationalSetup.mem_phiPolytope_iff.1 hZ).2.1 r₀
  have h0_eval := AffineMap.eqOn_affineSpan h_eqOn h0
  change ψ 0 = 1 at h0_eval
  rw [map_zero] at h0_eval
  norm_num at h0_eval

/-- For every subset $\varPhi \subseteq \varphi(M, S)$ of a setup with $N \ge 1$,
$0 \notin \mathrm{aff}(\varPhi)$. -/
theorem zero_notMem_affineSpan_of_subset_phiPolytope {S : OperationalSetup} (hm : 0 < S.numMeas)
    {Φ : Set S.StateVec} (hΦ : Φ ⊆ S.phiPolytope) :
    (0 : S.StateVec) ∉ affineSpan ℝ Φ :=
  fun h0 ↦ zero_notMem_affineSpan_phiPolytope hm (affineSpan_mono ℝ hΦ h0)

/-- Every map preserving convex combinations on a convex subset $\varPhi \subseteq \varphi(M, S)$
(with $N \ge 1$) extends to a linear map on `S.StateVec` (Appendix 3). -/
theorem exists_linearMap_eqOn_of_subset_phiPolytope {S : OperationalSetup} (hm : 0 < S.numMeas)
    {Φ : Set S.StateVec} (hΦ : Φ ⊆ S.phiPolytope) (hconv : Convex ℝ Φ)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {f : S.StateVec → W}
    (hf : PreservesConvexComboOn Φ f) :
    ∃ L : S.StateVec →ₗ[ℝ] W, Set.EqOn f L Φ :=
  exists_linearMap_eqOn_of_preserves_convexCombo_of_notMem_affineSpan hconv hf
    (zero_notMem_affineSpan_of_subset_phiPolytope hm hΦ)

/-! ### 3. Composed Preparation Dynamics $T_t$ vs. $F_t$ -/

/-- The composed preparation-device-plus-system time-evolution map
$T_t(\sum_i \lambda_i {}^{(\mathscr{D}+\mathscr{S})}\vec{Z}_i) = \sum_i \lambda_i F_t(\vec{Z}_i)$
(Appendix 3, equation `\label{eq:T-definition}`). -/
def composedMixtureFlow {S : OperationalSetup} (F : ℝ → S.StateVec → S.StateVec) {n : ℕ}
    (t : ℝ) (lam : Fin n → ℝ) (Z : Fin n → S.StateVec) : S.StateVec :=
  ∑ i : Fin n, lam i • F t (Z i)

lemma composedMixtureFlow_def {S : OperationalSetup} (F : ℝ → S.StateVec → S.StateVec) {n : ℕ}
    (t : ℝ) (lam : Fin n → ℝ) (Z : Fin n → S.StateVec) :
    composedMixtureFlow F t lam Z = ∑ i : Fin n, lam i • F t (Z i) := rfl

/-- Any mixture evolution $T_t(\sum_i \lambda_i \vec{Z}_i)$ lies in $\varphi(M, S)$ whenever the
mixture weights form a probability distribution and each $F_t(\vec{Z}_i) \in \varphi(M, S)$. -/
theorem composedMixtureFlow_mem_phiPolytope {S : OperationalSetup}
    (F : ℝ → S.StateVec → S.StateVec) {n : ℕ} (t : ℝ) {lam : Fin n → ℝ}
    (hlam : lam ∈ probSimplex (Fin n)) {Z : Fin n → S.StateVec}
    (hFZ : ∀ i : Fin n, F t (Z i) ∈ S.phiPolytope) :
    composedMixtureFlow F t lam Z ∈ S.phiPolytope := by
  have hprob := mem_probSimplex_iff.1 hlam
  exact S.convex_phiPolytope.sum_mem (fun i _ ↦ hprob.1 i) hprob.2 (fun i _ ↦ hFZ i)

/-- For a $50/50$ mixture of two states $\vec{Z}_1, \vec{Z}_2$, equation `\label{eq:T-definition}`
simplifies to $\frac{1}{2} F_t(\vec{Z}_1) + \frac{1}{2} F_t(\vec{Z}_2)$. -/
lemma composedMixtureFlow_two_midpoint_eq {S : OperationalSetup}
    (F : ℝ → S.StateVec → S.StateVec) (t : ℝ) (Z₁ Z₂ : S.StateVec) :
    composedMixtureFlow F t ![(1 / 2 : ℝ), 1 / 2] ![Z₁, Z₂] =
      (1 / 2 : ℝ) • F t Z₁ + (1 / 2 : ℝ) • F t Z₂ := by
  simp [composedMixtureFlow, Fin.sum_univ_two]

/-- The Moving Disk state flow $F_2$ does not agree on `continuousCoinStates` with any affine
map on `biasedCoinSetup.StateVec`. -/
theorem not_exists_affineMap_eqOn_movingDiskStateFlow :
    ¬ ∃ A : biasedCoinSetup.StateVec →ᵃ[ℝ] biasedCoinSetup.StateVec,
      Set.EqOn (movingDiskStateFlow 2) A continuousCoinStates := by
  rintro ⟨A, hA⟩
  let Z₁ := coinVec (7 / 10) (3 / 10)
  let Z₂ := coinVec (3 / 10) (7 / 10)
  have hZ₁ : Z₁ ∈ continuousCoinStates := by
    refine ⟨5 / 6, 1 / 6, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
    dsimp only [Z₁]
    rw [coinVec_inj]
    constructor <;> norm_num
  have hZ₂ : Z₂ ∈ continuousCoinStates := by
    refine ⟨1 / 6, 5 / 6, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
    dsimp only [Z₂]
    rw [coinVec_inj]
    constructor <;> norm_num
  have hmid : (1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂ ∈ continuousCoinStates :=
    convex_continuousCoinStates hZ₁ hZ₂ (by norm_num) (by norm_num) (by norm_num)
  have hline : (1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂ = AffineMap.lineMap Z₁ Z₂ (1 / 2 : ℝ) := by
    rw [AffineMap.lineMap_apply_module]
    norm_num
  have hconv : movingDiskStateFlow 2 ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂) =
      (1 / 2 : ℝ) • movingDiskStateFlow 2 Z₁ + (1 / 2 : ℝ) • movingDiskStateFlow 2 Z₂ := by
    rw [hA hmid, hA hZ₁, hA hZ₂, hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    norm_num
  exact movingDiskStateFlow_not_preserve_convexCombo hconv

/-- The Moving Disk state flow $F_2$ does not agree on `continuousCoinStates` with any linear map
on `biasedCoinSetup.StateVec`. -/
theorem not_exists_linearMap_eqOn_movingDiskStateFlow :
    ¬ ∃ L : biasedCoinSetup.StateVec →ₗ[ℝ] biasedCoinSetup.StateVec,
      Set.EqOn (movingDiskStateFlow 2) L continuousCoinStates := by
  rintro ⟨L, hL⟩
  exact not_exists_affineMap_eqOn_movingDiskStateFlow ⟨L.toAffineMap, hL⟩

/-- In the Moving Disk biased-coin example of Appendix 3 at $t = 2$, the composed preparation
evolution $T_2(\vec{Z}_{\mathrm{mix}})$ disagrees with
$F_2(\frac{1}{2}\vec{Z}_1 + \frac{1}{2}\vec{Z}_2)$ for $\vec{Z}_1 = (0.7, 0.3, 0)$ and
$\vec{Z}_2 = (0.3, 0.7, 0)$. -/
theorem composedMixtureFlow_two_midpoint_ne_movingDiskStateFlow :
    let Z₁ := coinVec (7 / 10) (3 / 10)
    let Z₂ := coinVec (3 / 10) (7 / 10)
    composedMixtureFlow movingDiskStateFlow 2 ![(1 / 2 : ℝ), 1 / 2] ![Z₁, Z₂] ≠
      movingDiskStateFlow 2 ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂) := by
  intro Z₁ Z₂ heq
  rw [composedMixtureFlow_two_midpoint_eq] at heq
  exact movingDiskStateFlow_not_preserve_convexCombo heq.symm

/-- Rational interval bounds $0.1353 < e^{-2} < 0.1354$. -/
theorem exp_neg_two_bounds :
    (1353 / 10000 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 1354 / 10000 := by
  have he2_eq : Real.exp (-2 : ℝ) = (Real.exp 1 * Real.exp 1)⁻¹ := by
    have h2 : (-2 : ℝ) = -(1 + 1) := by norm_num
    rw [h2, Real.exp_neg, Real.exp_add]
  have hlo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hhi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hsq_lo : (2.7182818283 : ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 :=
    mul_lt_mul' hlo.le hlo (by norm_num) (by linarith)
  have hsq_hi : Real.exp 1 * Real.exp 1 < (2.7182818286 : ℝ) * 2.7182818286 :=
    mul_lt_mul' hhi.le hhi (Real.exp_pos 1).le (by linarith)
  have hsq_pos : 0 < (2.7182818283 : ℝ) * 2.7182818283 := by norm_num
  have hexp_pos : 0 < Real.exp 1 * Real.exp 1 := mul_pos (Real.exp_pos 1) (Real.exp_pos 1)
  have hinv_lo : ((2.7182818286 : ℝ) * 2.7182818286)⁻¹ < (Real.exp 1 * Real.exp 1)⁻¹ :=
    inv_strictAnti₀ hexp_pos hsq_hi
  have hinv_hi : (Real.exp 1 * Real.exp 1)⁻¹ < ((2.7182818283 : ℝ) * 2.7182818283)⁻¹ :=
    inv_strictAnti₀ hsq_pos hsq_lo
  rw [← he2_eq] at hinv_lo hinv_hi
  constructor <;> linarith [show (1353 / 10000 : ℝ) < (2.7182818286 * 2.7182818286)⁻¹ by norm_num,
    show ((2.7182818283 : ℝ) * 2.7182818283)⁻¹ < 1354 / 10000 by norm_num]

private lemma movingDiskHeadFlow_two_bounds {zH : ℝ} (hu_pos : 0 < (4 / 5 - zH) / (3 / 5))
    (hu_le : (4 / 5 - zH) / (3 / 5) ≤ 1) {lo hi : ℝ}
    (hlo : lo < 4 / 5 - (3 / 5) * (((4 / 5 - zH) / (3 / 5)) /
      ((4 / 5 - zH) / (3 / 5) + (1 - (4 / 5 - zH) / (3 / 5)) * (1353 / 10000))))
    (hhi : 4 / 5 - (3 / 5) * (((4 / 5 - zH) / (3 / 5)) /
      ((4 / 5 - zH) / (3 / 5) + (1 - (4 / 5 - zH) / (3 / 5)) * (1354 / 10000))) < hi) :
    lo < movingDiskHeadFlow 2 zH ∧ movingDiskHeadFlow 2 zH < hi := by
  rcases exp_neg_two_bounds with ⟨he_lo, he_hi⟩
  let u : ℝ := (4 / 5 - zH) / (3 / 5)
  have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu_le
  let dlo : ℝ := u + (1 - u) * (1353 / 10000)
  let d : ℝ := u + (1 - u) * Real.exp (-2)
  let dhi : ℝ := u + (1 - u) * (1354 / 10000)
  have hdlo_pos : 0 < dlo := by dsimp [dlo]; positivity
  have hd_pos : 0 < d := by dsimp [d]; have := Real.exp_pos (-2 : ℝ); positivity
  have hdhi_pos : 0 < dhi := by dsimp [dhi]; positivity
  have hdlo_le : dlo ≤ d := by dsimp [dlo, d]; nlinarith
  have hd_le : d ≤ dhi := by dsimp [d, dhi]; nlinarith
  have hdiv_hi : u / d ≤ u / dlo := div_le_div_of_nonneg_left hu_pos.le hdlo_pos hdlo_le
  have hdiv_lo : u / dhi ≤ u / d := div_le_div_of_nonneg_left hu_pos.le hd_pos hd_le
  change lo < 4 / 5 - (3 / 5) * (u / dlo) at hlo
  change 4 / 5 - (3 / 5) * (u / dhi) < hi at hhi
  rw [movingDiskHeadFlow_def]
  change lo < 4 / 5 - (3 / 5) * (u / d) ∧ 4 / 5 - (3 / 5) * (u / d) < hi
  constructor <;> linarith

/-- Explicit numerical verification of Appendix 3 (lines 2592–2596): at $t = 2$ for
$\vec{Z}_1 = (0.7, 0.3, 0)$ and $\vec{Z}_2 = (0.3, 0.7, 0)$, we have
$F_2(\vec{Z}_1)_H \approx 0.44$, $F_2(\vec{Z}_2)_H \approx 0.22$,
$T_2(\vec{Z}_{\mathrm{mix}}) \approx (0.33, 0.67, 0)$, and
$F_2(\frac{1}{2}\vec{Z}_1 + \frac{1}{2}\vec{Z}_2) \approx (0.27, 0.73, 0)$ within $0.01$. -/
theorem movingDisk_two_midpoint_approx :
    let Z₁ := coinVec (7 / 10) (3 / 10)
    let Z₂ := coinVec (3 / 10) (7 / 10)
    let Tmix := composedMixtureFlow movingDiskStateFlow 2 ![(1 / 2 : ℝ), 1 / 2] ![Z₁, Z₂]
    let Fmix := movingDiskStateFlow 2 ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂)
    |movingDiskHeadFlow 2 (7 / 10) - 44 / 100| < 1 / 100 ∧
    |movingDiskHeadFlow 2 (3 / 10) - 22 / 100| < 1 / 100 ∧
    |Tmix (Sum.inl coinHeadsIdx) - 33 / 100| < 1 / 100 ∧
    |Tmix (Sum.inl coinTailsIdx) - 67 / 100| < 1 / 100 ∧
    |Fmix (Sum.inl coinHeadsIdx) - 27 / 100| < 1 / 100 ∧
    |Fmix (Sum.inl coinTailsIdx) - 73 / 100| < 1 / 100 := by
  intro Z₁ Z₂ Tmix Fmix
  have h7 := movingDiskHeadFlow_two_bounds (zH := 7 / 10) (by norm_num) (by norm_num)
    (lo := 435 / 1000) (hi := 445 / 1000) (by norm_num) (by norm_num)
  have h3 := movingDiskHeadFlow_two_bounds (zH := 3 / 10) (by norm_num) (by norm_num)
    (lo := 215 / 1000) (hi := 225 / 1000) (by norm_num) (by norm_num)
  have h5 := movingDiskHeadFlow_two_bounds (zH := 1 / 2) (by norm_num) (by norm_num)
    (lo := 265 / 1000) (hi := 275 / 1000) (by norm_num) (by norm_num)
  have hTmix_H : Tmix (Sum.inl coinHeadsIdx) =
      (1 / 2 : ℝ) * movingDiskHeadFlow 2 (7 / 10) +
        (1 / 2 : ℝ) * movingDiskHeadFlow 2 (3 / 10) := by
    simp [Tmix, composedMixtureFlow_two_midpoint_eq, Z₁, Z₂]
  have hTmix_T : Tmix (Sum.inl coinTailsIdx) = 1 - Tmix (Sum.inl coinHeadsIdx) := by
    simp only [Tmix, composedMixtureFlow_two_midpoint_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      movingDiskStateFlow_def, coinVec_heads, coinVec_tails, movingDiskTailFlow_def, Z₁, Z₂]
    ring
  have hFmix_H : Fmix (Sum.inl coinHeadsIdx) = movingDiskHeadFlow 2 (1 / 2) := by
    simp only [Fmix, Z₁, Z₂, coinVec_smul, coinVec_add, movingDiskStateFlow_def, coinVec_heads]
    norm_num
  have hFmix_T : Fmix (Sum.inl coinTailsIdx) = 1 - Fmix (Sum.inl coinHeadsIdx) := by
    simp only [Fmix, Z₁, Z₂, coinVec_smul, coinVec_add, movingDiskStateFlow_def,
      movingDiskTailFlow_def, coinVec_heads, coinVec_tails]
  refine ⟨abs_lt.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩,
    abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩,
    abs_lt.2 ⟨by linarith [h7.1, h3.1], by linarith [h7.2, h3.2]⟩,
    abs_lt.2 ⟨by linarith [h7.2, h3.2], by linarith [h7.1, h3.1]⟩,
    abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩,
    abs_lt.2 ⟨by linarith [h5.2], by linarith [h5.1]⟩⟩

end Papers.arxiv_2309_01928
