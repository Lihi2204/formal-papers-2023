module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03707.Frames

/-!
# Unipotent Shears, Schubert Cell Homeomorphism, $O(V', q')$-Equivariance, and Null Cones

This module formalizes the parabolic projection $\eta$, the unipotent radical $U < P_L$, the
Lorentzian orthogonal group $O(V', q')$, Lemmas 2 and 3, the Schubert cell homeomorphism
$h : V' \simeq_t L^{\mathrm{opp}}$, Proposition P1 ($O(V', q')$-equivariance of $h$), and Lemma L0
(characterization of $Q_{\hat{L}} \cap L^{\mathrm{opp}}$ as the image of the null cone of $q'$)
from Michael Kapovich and Bernhard Leeb, *Domains of discontinuity of Lorentzian affine group
actions* (`arXiv:2301.03707v1`, L351–365, L414–505).

## Main declarations

* `Papers.arxiv_2301_03707.OppositeFrame.leviEnd`: the projection map
  $w \mapsto \pi_{V'}(g w)$ inducing $\eta : P_L \to O(q')$.
* `Papers.arxiv_2301_03707.OppositeFrame.UnipotentRadical`: the unipotent radical $U < P_L$.
* `Papers.arxiv_2301_03707.OppositeFrame.HoroballStabilizer`: the horoball stabilizer
  $G'_L = U \rtimes O(q') < P_L$.
* `Papers.arxiv_2301_03707.OppositeFrame.LorentzOrthogonalGroup` and
  `Papers.arxiv_2301_03707.OppositeFrame.liftLorentzOrthogonal`: the Lorentzian orthogonal group
  $O(V', q')$ and its embedding into $G_{L, \hat{L}} < O(V, q)$ fixing $e$ and $f$.
* `Papers.arxiv_2301_03707.OppositeFrame.lemma_shear_mem_parabolic_and_unipotent`: Lemma 2
  (`main.tex`, L432–440).
* `Papers.arxiv_2301_03707.OppositeFrame.shearOrthogonal_add`,
  `Papers.arxiv_2301_03707.OppositeFrame.shearOrthogonal_injective`, and
  `Papers.arxiv_2301_03707.OppositeFrame.exists_shearOrthogonal_eq_of_mem_unipotentRadical`:
  Lemma 3 (`main.tex`, L442–446).
* `Papers.arxiv_2301_03707.OppositeFrame.schubertCellHomeomorph`: the homeomorphism
  $h : V' \simeq_t L^{\mathrm{opp}}$ (`main.tex`, L446–452).
* `Papers.arxiv_2301_03707.OppositeFrame.prop_P1_shear_conj` and
  `Papers.arxiv_2301_03707.OppositeFrame.prop_P1_schubertMap_equivariant`: Proposition P1
  (`main.tex`, L458–489).
* `Papers.arxiv_2301_03707.OppositeFrame.lem_L0_quadric_iff` and
  `Papers.arxiv_2301_03707.OppositeFrame.lem_L0_image_nullCone`: Lemma L0 (`main.tex`, L496–504).
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter
open scoped LinearAlgebra.Projectivization

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

/-! ### 1. Parabolic Projection $\eta$, Unipotent Radical $U$, and $O(V', q')$ -/

/-- The induced endomorphism $w \mapsto \pi_{V'}(g w)$ of $V' = (\mathrm{span}(e, f))^\perp$
associated to $g \in O(V, q)$, realizing the projection $\eta : P_L \to GL(V')$
(`main.tex`, L414–416, L438). -/
noncomputable def leviEnd (g : OrthogonalGroup n) :
    F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace :=
  F.projLorentz.comp (g.1.toLinearMap.comp F.lorentzSubspace.subtype)

@[simp]
theorem leviEnd_apply (g : OrthogonalGroup n) (w : F.lorentzSubspace) :
    F.leviEnd g w = F.projLorentz (g.1 w.1) := by rfl

@[simp]
theorem leviEnd_one : F.leviEnd 1 = LinearMap.id := by
  ext w
  simp [leviEnd_apply, F.projLorentz_of_mem w]

theorem bilinForm_e_map_of_fix_e {g : OrthogonalGroup n} (hg : g.1 F.e = F.e)
    (u : AmbientSpace n) :
    bilinForm n F.e (g.1 u) = bilinForm n F.e u := by
  have hg_orth : IsOrthogonal g.1 := (mem_orthogonalGroup_iff g.1).mp g.2
  calc
    bilinForm n F.e (g.1 u) = bilinForm n (g.1 F.e) (g.1 u) := by rw [hg]
    _ = bilinForm n F.e u := hg_orth.bilinForm_map F.e u

theorem map_coe_eq_of_fix_e {g : OrthogonalGroup n} (hg : g.1 F.e = F.e)
    (w : F.lorentzSubspace) :
    g.1 w.1 = bilinForm n F.f (g.1 w.1) • F.e + (F.leviEnd g w).1 := by
  have h1 := F.decomp_eq (g.1 w.1)
  have h2 : bilinForm n F.e (g.1 w.1) = 0 := by
    rw [F.bilinForm_e_map_of_fix_e hg, F.bilinForm_e_of_mem w.2]
  rw [h2, zero_smul, add_zero] at h1
  exact h1

/-- When $g_1, g_2 \in O(V, q)$ fix $e$, the projection $\eta$ is multiplicative:
$\eta(g_1 g_2) = \eta(g_1) \circ \eta(g_2)$ (`main.tex`, L414–416). -/
theorem leviEnd_mul_of_fix_e {g₁ g₂ : OrthogonalGroup n}
    (h₁ : g₁.1 F.e = F.e) (h₂ : g₂.1 F.e = F.e) :
    F.leviEnd (g₁ * g₂) = (F.leviEnd g₁).comp (F.leviEnd g₂) := by
  refine LinearMap.ext fun w ↦ ?_
  have h_apply : (g₁ * g₂).1 w.1 = g₁.1 (g₂.1 w.1) := by rfl
  rw [leviEnd_apply, h_apply, F.map_coe_eq_of_fix_e h₂ w, map_add, map_smul, h₁,
    map_add, map_smul, F.projLorentz_e, smul_zero, zero_add]
  rfl

/-- The horoball stabilizer subgroup $G'_L = U \rtimes O(q') < P_L$ consisting of orthogonal
transformations fixing the isotropic vector $e \in L$ (`main.tex`, L364–365). -/
def HoroballStabilizer : Subgroup (OrthogonalGroup n) where
  carrier := { g : OrthogonalGroup n | g.1 F.e = F.e }
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change g₁.1 (g₂.1 F.e) = F.e
    rw [h₂, h₁]
  one_mem' := rfl
  inv_mem' {g} h := by
    change g.1.symm F.e = F.e
    exact g.1.symm_apply_eq.mpr h.symm

@[simp]
theorem mem_horoballStabilizer_iff (g : OrthogonalGroup n) :
    g ∈ F.HoroballStabilizer ↔ g.1 F.e = F.e := by rfl

/-- The unipotent radical $U < P_L$ consisting of orthogonal transformations fixing $e \in L$ and
acting as the identity on $V' \cong L^\perp / L$ (`main.tex`, L340, L414–416, L438–439). -/
def UnipotentRadical : Subgroup (OrthogonalGroup n) where
  carrier := { g : OrthogonalGroup n | g.1 F.e = F.e ∧ F.leviEnd g = LinearMap.id }
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨F.HoroballStabilizer.mul_mem h₁.1 h₂.1, ?_⟩
    rw [F.leviEnd_mul_of_fix_e h₁.1 h₂.1, h₁.2, h₂.2, LinearMap.id_comp]
  one_mem' := ⟨rfl, F.leviEnd_one⟩
  inv_mem' {g} h := by
    have hinv_e : (g⁻¹).1 F.e = F.e := F.HoroballStabilizer.inv_mem h.1
    refine ⟨hinv_e, ?_⟩
    have hmul := F.leviEnd_mul_of_fix_e hinv_e h.1
    rw [inv_mul_cancel, F.leviEnd_one, h.2, LinearMap.comp_id] at hmul
    exact hmul.symm

@[simp]
theorem mem_unipotentRadical_iff (g : OrthogonalGroup n) :
    g ∈ F.UnipotentRadical ↔ g.1 F.e = F.e ∧ F.leviEnd g = LinearMap.id := by rfl

theorem unipotentRadical_le_horoballStabilizer :
    F.UnipotentRadical ≤ F.HoroballStabilizer :=
  fun _ hg ↦ hg.1

theorem horoballStabilizer_le_parabolicSubgroup :
    F.HoroballStabilizer ≤ ParabolicSubgroup F.L := by
  intro g hg
  have hge : g.1 F.e = F.e := (F.mem_horoballStabilizer_iff g).mp hg
  rw [mem_parabolicSubgroup_iff, orthogonalGroup_smul_def]
  ext1
  rw [L_def, coe_orthogonalActionF1_mk, F1.coe_mk]
  congr 1

theorem unipotentRadical_le_parabolicSubgroup :
    F.UnipotentRadical ≤ ParabolicSubgroup F.L :=
  F.unipotentRadical_le_horoballStabilizer.trans F.horoballStabilizer_le_parabolicSubgroup

/-- A linear equivalence $A \in GL(V')$ preserves the restricted Lorentzian quadratic form
$q' = q|_{V'}$ (`main.tex`, L357). -/
def IsLorentzOrthogonal (A : F.lorentzSubspace ≃ₗ[ℝ] F.lorentzSubspace) : Prop :=
  ∀ w : F.lorentzSubspace, F.lorentzQuadForm (A w) = F.lorentzQuadForm w

@[simp]
theorem isLorentzOrthogonal_iff (A : F.lorentzSubspace ≃ₗ[ℝ] F.lorentzSubspace) :
    F.IsLorentzOrthogonal A ↔
      ∀ w : F.lorentzSubspace, F.lorentzQuadForm (A w) = F.lorentzQuadForm w := by rfl

theorem IsLorentzOrthogonal.bilinForm_map {A : F.lorentzSubspace ≃ₗ[ℝ] F.lorentzSubspace}
    (hA : F.IsLorentzOrthogonal A) (u v : F.lorentzSubspace) :
    bilinForm n (A u).1 (A v).1 = bilinForm n u.1 v.1 := by
  have h1 := hA (u + v)
  have hu := hA u
  have hv := hA v
  simp only [lorentzQuadForm_apply, map_add, Submodule.coe_add, quadForm_add] at h1 hu hv
  linarith

/-- The Lorentzian orthogonal group $O(q') = O(V', q')$ of the codimension-two subspace
$V' = V_{L, \hat{L}}$ (`main.tex`, L352–357), instantiated via
`TauCeti.QuadraticMap.orthogonalGroup`. -/
noncomputable abbrev LorentzOrthogonalGroup :
    Subgroup (F.lorentzSubspace ≃ₗ[ℝ] F.lorentzSubspace) :=
  TauCeti.QuadraticMap.orthogonalGroup F.lorentzQuadForm

theorem mem_lorentzOrthogonalGroup_iff (A : F.lorentzSubspace ≃ₗ[ℝ] F.lorentzSubspace) :
    A ∈ F.LorentzOrthogonalGroup ↔ F.IsLorentzOrthogonal A :=
  TauCeti.QuadraticMap.mem_orthogonalGroup_iff

/-- Linear extension of $A \in \mathrm{End}(V')$ to $V = \mathrm{span}(e) \oplus \mathrm{span}(f)
\oplus V'$ fixing $e$ and $f$ (`main.tex`, L415, L461). -/
noncomputable def liftLorentzLinearMap (A : F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace) :
    AmbientSpace n →ₗ[ℝ] AmbientSpace n where
  toFun u :=
    bilinForm n F.f u • F.e + bilinForm n F.e u • F.f + (A (F.projLorentz u)).1
  map_add' u₁ u₂ := by
    simp only [map_add, Submodule.coe_add, add_smul]
    abel
  map_smul' c u := by
    simp only [map_smul, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

theorem liftLorentzLinearMap_apply (A : F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace)
    (u : AmbientSpace n) :
    F.liftLorentzLinearMap A u =
      bilinForm n F.f u • F.e + bilinForm n F.e u • F.f + (A (F.projLorentz u)).1 := by rfl

@[simp]
theorem liftLorentzLinearMap_e (A : F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace) :
    F.liftLorentzLinearMap A F.e = F.e := by
  simp [liftLorentzLinearMap_apply]

@[simp]
theorem liftLorentzLinearMap_f (A : F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace) :
    F.liftLorentzLinearMap A F.f = F.f := by
  simp [liftLorentzLinearMap_apply, F.bilinForm_e_f]

@[simp]
theorem liftLorentzLinearMap_coe (A : F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace)
    (w : F.lorentzSubspace) :
    F.liftLorentzLinearMap A w.1 = (A w).1 := by
  simp [liftLorentzLinearMap_apply, F.bilinForm_e_of_mem w.2, F.bilinForm_f_of_mem w.2]

@[simp]
theorem liftLorentzLinearMap_id :
    F.liftLorentzLinearMap LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun u ↦ ?_
  rw [liftLorentzLinearMap_apply, LinearMap.id_apply, LinearMap.id_apply]
  exact (F.decomp_eq u).symm

theorem liftLorentzLinearMap_comp (A₁ A₂ : F.lorentzSubspace →ₗ[ℝ] F.lorentzSubspace) :
    (F.liftLorentzLinearMap A₁).comp (F.liftLorentzLinearMap A₂) =
      F.liftLorentzLinearMap (A₁.comp A₂) := by
  refine LinearMap.ext fun u ↦ ?_
  have he : bilinForm n F.e (F.liftLorentzLinearMap A₂ u) = bilinForm n F.e u := by
    rw [liftLorentzLinearMap_apply, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, F.bilinForm_e_e, F.bilinForm_e_f,
      F.bilinForm_e_of_mem (A₂ (F.projLorentz u)).2]
    ring
  have hf : bilinForm n F.f (F.liftLorentzLinearMap A₂ u) = bilinForm n F.f u := by
    rw [liftLorentzLinearMap_apply, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, F.bilinForm_f_e, F.bilinForm_f_f,
      F.bilinForm_f_of_mem (A₂ (F.projLorentz u)).2]
    ring
  have hp : F.projLorentz (F.liftLorentzLinearMap A₂ u) = A₂ (F.projLorentz u) := by
    rw [liftLorentzLinearMap_apply, map_add, map_add, map_smul, map_smul,
      F.projLorentz_e, F.projLorentz_f, F.projLorentz_of_mem, smul_zero, smul_zero,
      add_zero, zero_add]
  rw [LinearMap.comp_apply, F.liftLorentzLinearMap_apply A₁ (F.liftLorentzLinearMap A₂ u),
    he, hf, hp, F.liftLorentzLinearMap_apply, LinearMap.comp_apply]

/-- The embedding of $O(V', q')$ into $O(V, q)$ extending $A \in O(V', q')$ by
$A(e) = e$ and $A(f) = f$ (`main.tex`, L351–358, L415, L461). -/
noncomputable def liftLorentzOrthogonal (A : F.LorentzOrthogonalGroup) :
    OrthogonalGroup n :=
  ⟨LinearEquiv.ofLinearMap
      (F.liftLorentzLinearMap A.1.toLinearMap)
      (F.liftLorentzLinearMap A.1.symm.toLinearMap)
      (by rw [F.liftLorentzLinearMap_comp, A.1.comp_symm, F.liftLorentzLinearMap_id])
      (by rw [F.liftLorentzLinearMap_comp, A.1.symm_comp, F.liftLorentzLinearMap_id]), by
    rw [mem_orthogonalGroup_iff, isOrthogonal_iff]
    intro u
    change quadForm n (F.liftLorentzLinearMap A.1.toLinearMap u) = quadForm n u
    rw [liftLorentzLinearMap_apply, F.quadForm_decomp]
    have hA : quadForm n (A.1 (F.projLorentz u)).1 =
        quadForm n (F.projLorentz u).1 := by
      have h1 : F.IsLorentzOrthogonal A.1 := (F.mem_lorentzOrthogonalGroup_iff A.1).mp A.2
      simpa only [lorentzQuadForm_apply] using h1 (F.projLorentz u)
    simp only [LinearEquiv.coe_coe, hA, ← F.quadForm_decomp, ← F.decomp_eq u]⟩

theorem liftLorentzOrthogonal_apply (A : F.LorentzOrthogonalGroup) (u : AmbientSpace n) :
    (F.liftLorentzOrthogonal A).1 u =
      bilinForm n F.f u • F.e + bilinForm n F.e u • F.f + (A.1 (F.projLorentz u)).1 := by rfl

@[simp]
theorem liftLorentzOrthogonal_apply_e (A : F.LorentzOrthogonalGroup) :
    (F.liftLorentzOrthogonal A).1 F.e = F.e :=
  F.liftLorentzLinearMap_e A.1.toLinearMap

@[simp]
theorem liftLorentzOrthogonal_apply_f (A : F.LorentzOrthogonalGroup) :
    (F.liftLorentzOrthogonal A).1 F.f = F.f :=
  F.liftLorentzLinearMap_f A.1.toLinearMap

@[simp]
theorem liftLorentzOrthogonal_apply_coe (A : F.LorentzOrthogonalGroup)
    (w : F.lorentzSubspace) :
    (F.liftLorentzOrthogonal A).1 w.1 = (A.1 w).1 :=
  F.liftLorentzLinearMap_coe A.1.toLinearMap w

@[simp]
theorem liftLorentzOrthogonal_inv (A : F.LorentzOrthogonalGroup) :
    (F.liftLorentzOrthogonal A)⁻¹ = F.liftLorentzOrthogonal A⁻¹ := by
  ext u
  rfl

theorem liftLorentzOrthogonal_mem_horoballStabilizer (A : F.LorentzOrthogonalGroup) :
    F.liftLorentzOrthogonal A ∈ F.HoroballStabilizer :=
  F.liftLorentzOrthogonal_apply_e A

theorem liftLorentzOrthogonal_mem_leviSubgroup (A : F.LorentzOrthogonalGroup) :
    F.liftLorentzOrthogonal A ∈ LeviSubgroup F.L F.Lhat := by
  rw [mem_leviSubgroup_iff]
  refine ⟨(mem_parabolicSubgroup_iff F.L _).mp
    (F.horoballStabilizer_le_parabolicSubgroup
      (F.liftLorentzOrthogonal_mem_horoballStabilizer A)), ?_⟩
  rw [orthogonalGroup_smul_def]
  ext1
  rw [Lhat_def, coe_orthogonalActionF1_mk, F1.coe_mk]
  congr 1
  exact F.liftLorentzOrthogonal_apply_f A

@[simp]
theorem leviEnd_liftLorentzOrthogonal (A : F.LorentzOrthogonalGroup) :
    F.leviEnd (F.liftLorentzOrthogonal A) = A.1.toLinearMap := by
  refine LinearMap.ext fun w ↦ ?_
  rw [leviEnd_apply, F.liftLorentzOrthogonal_apply_coe, F.projLorentz_of_mem]
  rfl

/-! ### 2. Lemma 2 (`main.tex`, L432–440): Shears Lie in $P_L$ and in the Unipotent Radical $U$ -/

/-- The unipotent shear $s_{v'} \in O(V, q)$ as an element of the orthogonal group
(`main.tex`, L420, L432–440). -/
noncomputable def shearOrth (v' : F.lorentzSubspace) : OrthogonalGroup n :=
  ⟨F.shear v', (mem_orthogonalGroup_iff _).mpr (F.isOrthogonal_shear v')⟩

@[simp]
theorem coe_shearOrth (v' : F.lorentzSubspace) :
    (F.shearOrth v').1 = F.shear v' := by rfl

theorem shearOrth_apply (v' : F.lorentzSubspace) (u : AmbientSpace n) :
    (F.shearOrth v').1 u = F.shearLinearMap v' u := by
  change F.shear v' u = F.shearLinearMap v' u
  exact F.shear_apply v' u

theorem shearOrth_apply_e (v' : F.lorentzSubspace) :
    (F.shearOrth v').1 F.e = F.e := by
  rw [shearOrth_apply, F.shearLinearMap_apply_e]

theorem shearOrth_mem_horoballStabilizer (v' : F.lorentzSubspace) :
    F.shearOrth v' ∈ F.HoroballStabilizer :=
  F.shearOrth_apply_e v'

/-- Item 1 of **Lemma 2** (`main.tex`, L435): for every $v' \in V'$, $s_{v'} \in P_L$. -/
theorem shearOrth_mem_parabolicSubgroup (v' : F.lorentzSubspace) :
    F.shearOrth v' ∈ ParabolicSubgroup F.L :=
  F.horoballStabilizer_le_parabolicSubgroup (F.shearOrth_mem_horoballStabilizer v')

/-- Item 2a of **Lemma 2** (`main.tex`, L438): $s_{v'}$ lies in the kernel of
$\eta : P_L \to GL(V')$. -/
@[simp]
theorem leviEnd_shearOrth (v' : F.lorentzSubspace) :
    F.leviEnd (F.shearOrth v') = LinearMap.id := by
  refine LinearMap.ext fun w ↦ ?_
  rw [leviEnd_apply, shearOrth_apply, F.shearLinearMap_apply_mem v' w.2,
    map_sub, map_smul, F.projLorentz_e, smul_zero, sub_zero, F.projLorentz_of_mem]
  rfl

/-- Item 2b of **Lemma 2** (`main.tex`, L438): $s_{v'}$ is unipotent, satisfying
$(s_{v'} - I)^3 = 0$. -/
theorem shearLinearMap_sub_id_pow_three (v' : F.lorentzSubspace) :
    (F.shearLinearMap v' - LinearMap.id) ^ 3 = 0 := by
  let N : AmbientSpace n →ₗ[ℝ] AmbientSpace n := F.shearLinearMap v' - LinearMap.id
  have hN_apply : ∀ u : AmbientSpace n,
      N u = bilinForm n F.e u • v'.1 -
        (bilinForm n v'.1 u + (1 / 2 : ℝ) * bilinForm n F.e u * quadForm n v'.1) • F.e := by
    intro u
    simp only [N, LinearMap.sub_apply, shearLinearMap_apply, LinearMap.id_apply]
    abel
  have hNe : N F.e = 0 := by
    simp [N, LinearMap.sub_apply]
  have hNv : N v'.1 = -(bilinForm n v'.1 v'.1 • F.e) := by
    dsimp only [N]
    rw [LinearMap.sub_apply, F.shearLinearMap_apply_mem v' v'.2, LinearMap.id_apply,
      sub_sub_cancel_left]
  refine LinearMap.ext fun u ↦ ?_
  have hN2 : N (N u) = -(bilinForm n F.e u • (bilinForm n v'.1 v'.1 • F.e)) := by
    rw [hN_apply u, map_sub, map_smul, map_smul, hNv, hNe, smul_zero, sub_zero, smul_neg]
  change N (N (N u)) = 0
  rw [hN2, map_neg, map_smul, map_smul, hNe, smul_zero, smul_zero, neg_zero]

/-- In particular (`main.tex`, L439), $s_{v'} \in U$ for every $v' \in V'$. -/
theorem shearOrth_mem_unipotentRadical (v' : F.lorentzSubspace) :
    F.shearOrth v' ∈ F.UnipotentRadical :=
  ⟨F.shearOrth_apply_e v', F.leviEnd_shearOrth v'⟩

/-- **Lemma 2** (`main.tex`, L432–440): For each shear $s = s_{v'}$ ($v' \in V'$),
(1) $s \in P_L$, and (2) $s$ lies in the kernel of $\eta : P_L \to GL(V')$ and is unipotent;
in particular, $s \in U$. -/
theorem lemma_shear_mem_parabolic_and_unipotent (v' : F.lorentzSubspace) :
    F.shearOrth v' ∈ ParabolicSubgroup F.L ∧
    F.leviEnd (F.shearOrth v') = LinearMap.id ∧
    (F.shearLinearMap v' - LinearMap.id) ^ 3 = 0 ∧
    F.shearOrth v' ∈ F.UnipotentRadical :=
  ⟨F.shearOrth_mem_parabolicSubgroup v',
    F.leviEnd_shearOrth v',
    F.shearLinearMap_sub_id_pow_three v',
    F.shearOrth_mem_unipotentRadical v'⟩

/-! ### 3. Lemma 3 (`main.tex`, L442–446): Isomorphism $\phi : V' \to U$ -/

@[simp]
theorem shearOrth_zero : F.shearOrth 0 = 1 := by
  ext1
  exact F.shear_zero

/-- The map $\phi : v' \mapsto s_{v'}$ is a group homomorphism from $(V', +)$ to $U < O(V, q)$
(`main.tex`, L442–444). -/
theorem shearOrth_add (u' v' : F.lorentzSubspace) :
    F.shearOrth (u' + v') = F.shearOrth u' * F.shearOrth v' := by
  ext1
  exact F.shear_add u' v'

@[simp]
theorem shearOrth_neg (v' : F.lorentzSubspace) :
    F.shearOrth (-v') = (F.shearOrth v')⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← F.shearOrth_add, neg_add_cancel, F.shearOrth_zero]

theorem shearOrth_sub (u' v' : F.lorentzSubspace) :
    F.shearOrth (u' - v') = F.shearOrth u' * (F.shearOrth v')⁻¹ := by
  rw [sub_eq_add_neg, F.shearOrth_add, F.shearOrth_neg]

@[simp]
theorem projLorentz_schubertVec (v' : F.lorentzSubspace) :
    F.projLorentz (F.schubertVec v') = v' := by
  rw [schubertVec_def, map_add, map_add, map_smul, F.projLorentz_e, F.projLorentz_f,
    F.projLorentz_of_mem, smul_zero, add_zero, zero_add]

theorem shear_apply_f (v' : F.lorentzSubspace) :
    F.shear v' F.f = F.schubertVec v' := by
  rw [F.shear_apply, F.shearLinearMap_apply_f, ← F.schubertVec_def]

theorem schubertMap_eq_shearOrth_smul (v' : F.lorentzSubspace) :
    F.schubertMap v' = F.shearOrth v' • F.Lhat := by
  ext1
  rw [F.schubertMap_eq_mk, orthogonalGroup_smul_def, F.Lhat_def,
    coe_orthogonalActionF1_mk, F1.coe_mk]
  congr 1
  exact (F.shear_apply_f v').symm

theorem shear_injective : Function.Injective F.shear := by
  intro u' v' h
  have hf : F.projLorentz (F.shear u' F.f) = F.projLorentz (F.shear v' F.f) := by rw [h]
  rw [F.shear_apply_f, F.shear_apply_f, F.projLorentz_schubertVec,
    F.projLorentz_schubertVec] at hf
  exact hf

theorem shearOrth_injective : Function.Injective F.shearOrth := by
  intro u' v' h
  exact F.shear_injective (Subtype.ext_iff.mp h)

/-- Continuity of the uncurried shear action $(v', u) \mapsto s_{v'}(u)$ (`main.tex`, L443). -/
theorem continuous_shear_uncurried :
    Continuous fun p : F.lorentzSubspace × AmbientSpace n ↦ F.shear p.1 p.2 := by
  simp only [shear_apply, shearLinearMap_apply]
  have h_v : Continuous fun p : F.lorentzSubspace × AmbientSpace n ↦ p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have h_u : Continuous fun p : F.lorentzSubspace × AmbientSpace n ↦ p.2 :=
    continuous_snd
  have h_eu : Continuous fun p : F.lorentzSubspace × AmbientSpace n ↦ bilinForm n F.e p.2 :=
    (continuous_bilinForm n).comp (continuous_const.prodMk h_u)
  have h_vu : Continuous fun p : F.lorentzSubspace × AmbientSpace n ↦ bilinForm n p.1.1 p.2 :=
    (continuous_bilinForm n).comp (h_v.prodMk h_u)
  have h_qv : Continuous fun p : F.lorentzSubspace × AmbientSpace n ↦ quadForm n p.1.1 :=
    (continuous_quadForm n).comp h_v
  exact (h_u.add (h_eu.smul h_v)).sub
    ((h_vu.add ((continuous_const.mul h_eu).mul h_qv)).smul continuous_const)

/-- Continuity of the operator-valued shear map $v' \mapsto s_{v'}$ (`main.tex`, L443). -/
theorem continuous_shearLinearMap :
    Continuous fun v' : F.lorentzSubspace ↦
      (F.shearLinearMap v').toContinuousLinearMap := by
  refine continuous_clm_apply.mpr fun u ↦ ?_
  have h : (fun v' : F.lorentzSubspace ↦ (F.shearLinearMap v').toContinuousLinearMap u) =
      fun v' : F.lorentzSubspace ↦ F.shear v' u := by
    ext1 v'
    exact (F.shear_apply v' u).symm
  rw [h]
  exact F.continuous_shear_uncurried.comp (continuous_id.prodMk continuous_const)

/-- Surjectivity and unique factorization of $\phi : V' \to U$: every $g \in U$ is of the form
$s_{v'}$ for a unique $v' \in V'$, namely $v' = \pi_{V'}(g f)$ (`main.tex`, L446). -/
theorem exists_shearOrth_eq_of_mem_unipotentRadical {g : OrthogonalGroup n}
    (hg : g ∈ F.UnipotentRadical) :
    ∃! v' : F.lorentzSubspace, F.shearOrth v' = g := by
  rcases (F.mem_unipotentRadical_iff g).mp hg with ⟨hge, hg_levi⟩
  have hg_orth : IsOrthogonal g.1 := (mem_orthogonalGroup_iff g.1).mp g.2
  let v' : F.lorentzSubspace := F.projLorentz (g.1 F.f)
  refine ⟨v', ?_, fun u' hu' ↦ ?_⟩
  · have hgw : ∀ w : F.lorentzSubspace,
        g.1 w.1 = bilinForm n F.f (g.1 w.1) • F.e + w.1 := by
      intro w
      have h1 := F.map_coe_eq_of_fix_e hge w
      have h2 : F.leviEnd g w = w := by rw [hg_levi, LinearMap.id_apply]
      rw [h2] at h1
      exact h1
    have hgf_e : bilinForm n F.e (g.1 F.f) = 1 := by
      rw [F.bilinForm_e_map_of_fix_e hge, F.bilinForm_e_f]
    have hgf_decomp : g.1 F.f = bilinForm n F.f (g.1 F.f) • F.e + F.f + v'.1 := by
      have h1 := F.decomp_eq (g.1 F.f)
      rw [hgf_e, one_smul] at h1
      exact h1
    have hgf_coeff : bilinForm n F.f (g.1 F.f) = -(1 / 2 : ℝ) * quadForm n v'.1 := by
      have hq : quadForm n (g.1 F.f) = 0 := by
        rw [(isOrthogonal_iff g.1).mp hg_orth F.f, F.quadForm_f]
      have hqd := F.quadForm_decomp (bilinForm n F.f (g.1 F.f)) 1 v'
      rw [one_smul, ← hgf_decomp, hq] at hqd
      linarith
    have h_on_f : F.shearLinearMap v' F.f = g.1 F.f := by
      rw [F.shearLinearMap_apply_f, hgf_decomp, hgf_coeff]
    have h_on_w : ∀ w : F.lorentzSubspace, F.shearLinearMap v' w.1 = g.1 w.1 := by
      intro w
      have h_orth_fw : bilinForm n (g.1 F.f) (g.1 w.1) = 0 := by
        rw [hg_orth.bilinForm_map, F.bilinForm_f_of_mem w.2]
      rw [hgf_decomp, hgw w] at h_orth_fw
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        F.bilinForm_e_e, F.bilinForm_f_e, F.bilinForm_e_of_mem w.2,
        F.bilinForm_f_of_mem w.2, F.bilinForm_of_mem_e v'.2] at h_orth_fw
      have hfw : bilinForm n F.f (g.1 w.1) = -bilinForm n v'.1 w.1 := by linarith
      rw [F.shearLinearMap_apply_mem v' w.2, hgw w, hfw, neg_smul]
      abel
    ext u
    have hu := F.decomp_eq u
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    simp only [shearOrth_apply, map_add, map_smul, F.shearLinearMap_apply_e,
      hge, h_on_f, h_on_w (F.projLorentz u)]
  · have h_f : (F.shearOrth u').1 F.f = g.1 F.f := by rw [hu']
    have h_proj : F.projLorentz ((F.shearOrth u').1 F.f) = v' :=
      congrArg F.projLorentz h_f
    rw [coe_shearOrth, F.shear_apply_f, F.projLorentz_schubertVec] at h_proj
    exact h_proj

/-- **Lemma 3** (`main.tex`, L442–446): The map $\phi : v' \mapsto s_{v'}$ is a continuous
injective group homomorphism from $(V', +)$ into the unipotent radical $U < P_L$, and in fact a
group isomorphism onto $U$. -/
theorem lemma_phi_continuous_monomorphism :
    (∀ u' v' : F.lorentzSubspace, F.shearOrth (u' + v') = F.shearOrth u' * F.shearOrth v') ∧
    Function.Injective F.shearOrth ∧
    Continuous (fun v' : F.lorentzSubspace ↦ (F.shearLinearMap v').toContinuousLinearMap) ∧
    (∀ v' : F.lorentzSubspace, F.shearOrth v' ∈ F.UnipotentRadical) ∧
    (∀ g ∈ F.UnipotentRadical, ∃! v' : F.lorentzSubspace, F.shearOrth v' = g) :=
  ⟨F.shearOrth_add, F.shearOrth_injective, F.continuous_shearLinearMap,
    F.shearOrth_mem_unipotentRadical, fun _ hg ↦ F.exists_shearOrth_eq_of_mem_unipotentRadical hg⟩

/-! ### 4. Homeomorphism $h : V' \simeq_t L^{\mathrm{opp}}$ (`main.tex`, L446–452) -/

theorem continuous_schubertVec : Continuous F.schubertVec := by
  have h : F.schubertVec =
      fun v' : F.lorentzSubspace ↦ (-(1 / 2 : ℝ) * quadForm n v'.1) • F.e + F.f + v'.1 :=
    funext F.schubertVec_def
  rw [h]
  exact (((continuous_const.mul ((continuous_quadForm n).comp continuous_subtype_val)).smul
    continuous_const).add continuous_const).add continuous_subtype_val

theorem continuous_schubertMap : Continuous F.schubertMap := by
  refine Continuous.subtype_mk ?_ _
  have h : (fun v' : F.lorentzSubspace ↦ (F.schubertMap v' : ℙ ℝ (AmbientSpace n))) =
      fun v' ↦ Projectivization.mk ℝ (F.schubertVec v') (F.schubertVec_ne_zero v') := by
    ext1 v'
    rw [F.schubertMap_eq_mk, F1.coe_mk]
  rw [h]
  exact Projectivization.continuous_mk F.continuous_schubertVec F.schubertVec_ne_zero

/-- The Schubert cell parameterization $h : V' \to L^{\mathrm{opp}}$ sending
$v' \mapsto s_{v'}(\hat{L})$ (`main.tex`, L446–452). -/
noncomputable def schubertCellMap (v' : F.lorentzSubspace) : OppositeCell F.L :=
  ⟨F.schubertMap v', F.schubertMap_mem_oppositeCell v'⟩

@[simp]
theorem coe_schubertCellMap (v' : F.lorentzSubspace) :
    (F.schubertCellMap v' : F1 n) = F.schubertMap v' := by rfl

theorem continuous_schubertCellMap : Continuous F.schubertCellMap :=
  Continuous.subtype_mk F.continuous_schubertMap _

/-- Auxiliary scale-invariant projection chart $\mathbb{P}(V) \to V'$ sending $[u]$ to
$\langle e, u \rangle^{-1} \pi_{V'}(u)$. -/
private noncomputable def projChart (p : ℙ ℝ (AmbientSpace n)) : F.lorentzSubspace :=
  (bilinForm n F.e p.rep)⁻¹ • F.projLorentz p.rep

private theorem projChart_mk (u : AmbientSpace n) (hu : u ≠ 0) :
    F.projChart (Projectivization.mk ℝ u hu) =
      (bilinForm n F.e u)⁻¹ • F.projLorentz u := by
  dsimp only [projChart]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  have h_cancel : (a : ℝ)⁻¹ * (bilinForm n F.e u)⁻¹ * (a : ℝ) = (bilinForm n F.e u)⁻¹ := by
    rw [mul_right_comm, inv_mul_cancel₀ a.ne_zero, one_mul]
  rw [← ha, Units.smul_def, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
    mul_inv, smul_smul, h_cancel]

/-- The inverse Schubert cell map $(L^{\mathrm{opp}} \to V')$ sending
$L' = \mathrm{span}(u) \in L^{\mathrm{opp}}$ to $\langle e, u \rangle^{-1} \pi_{V'}(u)$
(`main.tex`, L446–452). -/
noncomputable def schubertCellInv (L' : OppositeCell F.L) : F.lorentzSubspace :=
  (bilinForm n F.e L'.1.1.rep)⁻¹ • F.projLorentz L'.1.1.rep

theorem schubertCellInv_apply (L' : OppositeCell F.L) :
    F.schubertCellInv L' =
      (bilinForm n F.e L'.1.1.rep)⁻¹ • F.projLorentz L'.1.1.rep := by rfl

/-- `schubertCellInv` is independent of the choice of nonzero null representative vector
$u \in L'$. -/
theorem schubertCellInv_mk (u : AmbientSpace n) (hu : u ≠ 0) (hqu : quadForm n u = 0)
    (hopp : F1.mk u hu hqu ∈ OppositeCell F.L) :
    F.schubertCellInv ⟨F1.mk u hu hqu, hopp⟩ =
      (bilinForm n F.e u)⁻¹ • F.projLorentz u := by
  change F.projChart (F1.mk u hu hqu).1 = _
  rw [F1.coe_mk, F.projChart_mk]

@[simp]
theorem schubertCellInv_schubertCellMap (v' : F.lorentzSubspace) :
    F.schubertCellInv (F.schubertCellMap v') = v' := by
  have hmk : F.schubertCellMap v' =
      ⟨F1.mk (F.schubertVec v') (F.schubertVec_ne_zero v') (F.quadForm_schubertVec v'),
        by rw [← F.schubertMap_eq_mk]; exact F.schubertMap_mem_oppositeCell v'⟩ := by
    ext1
    exact F.schubertMap_eq_mk v'
  rw [hmk, F.schubertCellInv_mk, F.bilinForm_e_schubertVec, inv_one, one_smul,
    F.projLorentz_schubertVec]

theorem bilinForm_e_rep_ne_zero_of_mem_oppositeCell {L' : F1 n}
    (hL' : L' ∈ OppositeCell F.L) :
    bilinForm n F.e L'.1.rep ≠ 0 := by
  have h1 : F.L = F1.mk F.e F.e_ne_zero F.quadForm_e := F.L_def
  have h2 : L' = F1.mk L'.1.rep L'.1.rep_ne_zero L'.quadForm_rep := by
    ext1
    exact L'.1.mk_rep.symm.trans (F1.coe_mk _ _ _).symm
  rw [mem_oppositeCell_iff, h1, h2, areOpposite_mk_iff] at hL'
  exact hL'

@[simp]
theorem schubertCellMap_schubertCellInv (L' : OppositeCell F.L) :
    F.schubertCellMap (F.schubertCellInv L') = L' := by
  let u : AmbientSpace n := L'.1.1.rep
  have heu : bilinForm n F.e u ≠ 0 :=
    F.bilinForm_e_rep_ne_zero_of_mem_oppositeCell L'.2
  let c : ℝ := (bilinForm n F.e u)⁻¹
  have hc : c ≠ 0 := inv_ne_zero heu
  let v' : F.lorentzSubspace := F.schubertCellInv L'
  let w : AmbientSpace n := c • u
  have hew : bilinForm n F.e w = 1 := by
    dsimp only [w, c]
    rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ heu]
  have hpw : F.projLorentz w = v' := by
    dsimp only [w, v', c, schubertCellInv]
    rw [LinearMap.map_smul]
  have hqw : quadForm n w = 0 := by
    dsimp only [w]
    rw [quadForm_smul, L'.1.quadForm_rep, mul_zero]
  have hw_decomp : w = bilinForm n F.f w • F.e + F.f + v'.1 := by
    have h1 := F.decomp_eq w
    rw [hew, one_smul, hpw] at h1
    exact h1
  have hfw : bilinForm n F.f w = -(1 / 2 : ℝ) * quadForm n v'.1 := by
    have hqd := F.quadForm_decomp (bilinForm n F.f w) 1 v'
    rw [one_smul, ← hw_decomp, hqw] at hqd
    linarith
  have hw_eq : F.schubertVec v' = c • u := by
    rw [F.schubertVec_def, ← hfw, ← hw_decomp]
  ext1
  ext1
  rw [coe_schubertCellMap, F.schubertMap_eq_mk, F1.coe_mk]
  conv_rhs => rw [← L'.1.1.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨Units.mk0 c hc, hw_eq.symm⟩

theorem continuous_schubertCellInv : Continuous F.schubertCellInv := by
  rw [continuous_iff_continuousAt]
  intro L'
  have h_comp : F.projChart ∘ Projectivization.mk' ℝ =
      fun v : { v : AmbientSpace n // v ≠ 0 } ↦
        (bilinForm n F.e v.1)⁻¹ • F.projLorentz v.1 := by
    ext1 ⟨v, hv⟩
    rw [Function.comp_apply, Projectivization.mk'_eq_mk, F.projChart_mk]
  let v₀ : { v : AmbientSpace n // v ≠ 0 } := ⟨L'.1.1.rep, L'.1.1.rep_ne_zero⟩
  have hv₀ : Projectivization.mk' ℝ v₀ = L'.1.1 := L'.1.1.mk_rep
  have h_ne : bilinForm n F.e v₀.1 ≠ 0 :=
    F.bilinForm_e_rep_ne_zero_of_mem_oppositeCell L'.2
  have h_cont_at_v₀ : ContinuousAt (F.projChart ∘ Projectivization.mk' ℝ) v₀ := by
    rw [h_comp]
    have h1 : Continuous fun v : { v : AmbientSpace n // v ≠ 0 } ↦ bilinForm n F.e v.1 :=
      (bilinForm n F.e).continuous_of_finiteDimensional.comp continuous_subtype_val
    have h2 : Continuous fun v : { v : AmbientSpace n // v ≠ 0 } ↦ F.projLorentz v.1 :=
      F.projLorentz.continuous_of_finiteDimensional.comp continuous_subtype_val
    exact (h1.continuousAt.inv₀ h_ne).smul h2.continuousAt
  have h_cont_at_p : ContinuousAt F.projChart L'.1.1 := by
    rw [← hv₀]
    exact Projectivization.isOpenQuotientMap_mk'.continuousAt_comp_iff.mp h_cont_at_v₀
  have h_sub : Continuous fun x : OppositeCell F.L ↦ x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ContinuousAt.comp (f := fun x : OppositeCell F.L ↦ x.1.1) h_cont_at_p h_sub.continuousAt

/-- The Schubert cell homeomorphism $h : V' \simeq_t L^{\mathrm{opp}}$ identifying the open
Schubert cell $L^{\mathrm{opp}}$ with the Lorentzian vector space $V'$ (`main.tex`, L446–452). -/
noncomputable def schubertCellHomeomorph : F.lorentzSubspace ≃ₜ OppositeCell F.L where
  toFun := F.schubertCellMap
  invFun := F.schubertCellInv
  left_inv := F.schubertCellInv_schubertCellMap
  right_inv := F.schubertCellMap_schubertCellInv
  continuous_toFun := F.continuous_schubertCellMap
  continuous_invFun := F.continuous_schubertCellInv

@[simp]
theorem schubertCellHomeomorph_apply (v' : F.lorentzSubspace) :
    F.schubertCellHomeomorph v' = F.schubertCellMap v' := by rfl

@[simp]
theorem schubertCellHomeomorph_symm_apply (L' : OppositeCell F.L) :
    F.schubertCellHomeomorph.symm L' = F.schubertCellInv L' := by rfl

/-! ### 5. Proposition P1 (`\label{prop:P1}`, `main.tex`, L458–489): $O(V', q')$-Equivariance -/

/-- Conjugation formula in the proof of **Proposition P1** (`main.tex`, L464–489):
for every $A \in O(V', q')$ and $v' \in V'$, $s_{A v'} = A s_{v'} A^{-1}$. -/
theorem prop_P1_shear_conj (A : F.LorentzOrthogonalGroup) (v' : F.lorentzSubspace) :
    F.shearOrth (A.1 v') =
      F.liftLorentzOrthogonal A * F.shearOrth v' * (F.liftLorentzOrthogonal A)⁻¹ := by
  have h_rhs_apply : ∀ u : AmbientSpace n,
      (F.liftLorentzOrthogonal A * F.shearOrth v' * (F.liftLorentzOrthogonal A)⁻¹).1 u =
        (F.liftLorentzOrthogonal A).1
          (F.shearLinearMap v' ((F.liftLorentzOrthogonal A⁻¹).1 u)) := by
    intro u
    rw [F.liftLorentzOrthogonal_inv]
    change (F.liftLorentzOrthogonal A).1
      ((F.shearOrth v').1 ((F.liftLorentzOrthogonal A⁻¹).1 u)) = _
    rw [F.shearOrth_apply]
  -- Step 1 (`main.tex`, L468–470): verification on `e`.
  have h_e : F.shearLinearMap (A.1 v') F.e =
      (F.liftLorentzOrthogonal A).1
        (F.shearLinearMap v' ((F.liftLorentzOrthogonal A⁻¹).1 F.e)) := by
    simp
  -- Step 2 (`main.tex`, L474–480): verification on `f`.
  have h_f : F.shearLinearMap (A.1 v') F.f =
      (F.liftLorentzOrthogonal A).1
        (F.shearLinearMap v' ((F.liftLorentzOrthogonal A⁻¹).1 F.f)) := by
    have h1 : F.IsLorentzOrthogonal A.1 := (F.mem_lorentzOrthogonalGroup_iff A.1).mp A.2
    have hqA : quadForm n (A.1 v').1 = quadForm n v'.1 := by
      simpa only [lorentzQuadForm_apply] using h1 v'
    rw [F.liftLorentzOrthogonal_apply_f, F.shearLinearMap_apply_f, F.shearLinearMap_apply_f,
      hqA, map_add, map_add, map_smul, F.liftLorentzOrthogonal_apply_e,
      F.liftLorentzOrthogonal_apply_f, F.liftLorentzOrthogonal_apply_coe]
  -- Step 3 (`main.tex`, L482–488): verification on `w ∈ V'`.
  have h_w : ∀ w : F.lorentzSubspace,
      F.shearLinearMap (A.1 v') w.1 =
        (F.liftLorentzOrthogonal A).1
          (F.shearLinearMap v' ((F.liftLorentzOrthogonal A⁻¹).1 w.1)) := by
    intro w
    have h1 : F.IsLorentzOrthogonal A.1 := (F.mem_lorentzOrthogonalGroup_iff A.1).mp A.2
    have h_inv_w : (F.liftLorentzOrthogonal A⁻¹).1 w.1 = (A.1.symm w).1 :=
      F.liftLorentzOrthogonal_apply_coe A⁻¹ w
    have h_bilin : bilinForm n v'.1 (A.1.symm w).1 = bilinForm n (A.1 v').1 w.1 := by
      have h2 := IsLorentzOrthogonal.bilinForm_map F h1 v' (A.1.symm w)
      rw [A.1.apply_symm_apply] at h2
      exact h2.symm
    rw [h_inv_w, F.shearLinearMap_apply_mem v' (A.1.symm w).2, map_sub, map_smul,
      F.liftLorentzOrthogonal_apply_coe, F.liftLorentzOrthogonal_apply_e,
      A.1.apply_symm_apply, h_bilin, F.shearLinearMap_apply_mem (A.1 v') w.2]
  ext u
  rw [shearOrth_apply, h_rhs_apply]
  have hu := F.decomp_eq u
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_add, map_smul, h_e, h_f, h_w (F.projLorentz u)]

/-- **Proposition P1** (`\label{prop:P1}`, `main.tex`, L458–460): The Schubert cell map
$h : V' \to L^{\mathrm{opp}}$ is equivariant with respect to the actions of $O(V', q')$. -/
theorem prop_P1_schubertMap_equivariant (A : F.LorentzOrthogonalGroup)
    (v' : F.lorentzSubspace) :
    F.schubertMap (A.1 v') = F.liftLorentzOrthogonal A • F.schubertMap v' := by
  have h_fix_Lhat : (F.liftLorentzOrthogonal A)⁻¹ • F.Lhat = F.Lhat := by
    have hmem := (mem_leviSubgroup_iff F.L F.Lhat _).mp
      (F.liftLorentzOrthogonal_mem_leviSubgroup A)
    rw [inv_smul_eq_iff, hmem.2]
  rw [F.schubertMap_eq_shearOrth_smul, F.prop_P1_shear_conj A v', mul_smul, mul_smul,
    h_fix_Lhat, ← F.schubertMap_eq_shearOrth_smul]

/-- Translation equivariance of $h : V' \to L^{\mathrm{opp}}$ under the unipotent shear action:
$h(u' + v') = s_{u'}(h(v'))$ (`main.tex`, L408, L446–449). -/
theorem schubertMap_add (u' v' : F.lorentzSubspace) :
    F.schubertMap (u' + v') = F.shearOrth u' • F.schubertMap v' := by
  rw [F.schubertMap_eq_shearOrth_smul, F.shearOrth_add, mul_smul,
    ← F.schubertMap_eq_shearOrth_smul]

/-! ### 6. Lemma L0 (`\label{lem:L0}`, `main.tex`, L496–504): Null Cone and $Q_{\hat{L}}$ -/

/-- Equation L503 of `main.tex`: $\langle f, s_{v'}(f) \rangle = -\frac{1}{2} q(v')$. -/
theorem bilinForm_f_schubertVec (v' : F.lorentzSubspace) :
    bilinForm n F.f (F.schubertVec v') = -(1 / 2 : ℝ) * F.lorentzQuadForm v' := by
  rw [F.schubertVec_def, lorentzQuadForm_apply]
  simp [F.bilinForm_f_e, F.bilinForm_f_f, F.bilinForm_f_of_mem v'.2]

/-- **Lemma L0**, part 1 (`\label{lem:L0}`, `main.tex`, L496–498): For all $v' \in V'$,
$q'(v') = 0$ if and only if $h(v') \in Q_{\hat{L}}$. -/
theorem lem_L0_quadric_iff (v' : F.lorentzSubspace) :
    F.lorentzQuadForm v' = 0 ↔ F.schubertMap v' ∈ QuadricAtInfinity F.Lhat := by
  rw [mem_quadricAtInfinity_iff, Lhat_def, F.schubertMap_eq_mk, spanIsotropic_mk_iff,
    F.bilinForm_f_schubertVec]
  constructor <;> intro h <;> linarith

/-- **Lemma L0**, part 2 (`\label{lem:L0}`, `main.tex`, L497–499):
$Q_{\hat{L}} \cap L^{\mathrm{opp}}$ is the image under $h$ of the null cone
$\{ v' \in V' \mid q'(v') = 0 \}$ in $V'$. -/
theorem lem_L0_image_nullCone :
    QuadricAtInfinity F.Lhat ∩ OppositeCell F.L =
      F.schubertMap '' { v' : F.lorentzSubspace | F.lorentzQuadForm v' = 0 } := by
  ext L'
  constructor
  · rintro ⟨hQ, hopp⟩
    let v' : F.lorentzSubspace := F.schubertCellInv ⟨L', hopp⟩
    have hv'_eq : F.schubertMap v' = L' :=
      congrArg Subtype.val (F.schubertCellMap_schubertCellInv ⟨L', hopp⟩)
    refine ⟨v', ?_, hv'_eq⟩
    rw [mem_ofPred_eq, F.lem_L0_quadric_iff, hv'_eq]
    exact hQ
  · rintro ⟨v', hv', rfl⟩
    exact ⟨(F.lem_L0_quadric_iff v').mp hv', F.schubertMap_mem_oppositeCell v'⟩

/-- Translated null-cone characterization (`main.tex`, L493–499): for any $u', v' \in V'$,
$h(v') \in Q_{h(u')}$ if and only if $q'(v' - u') = 0$. -/
theorem schubertMap_mem_quadricAtInfinity_schubertMap_iff (u' v' : F.lorentzSubspace) :
    F.schubertMap v' ∈ QuadricAtInfinity (F.schubertMap u') ↔
      F.lorentzQuadForm (v' - u') = 0 := by
  have hv' : F.schubertMap v' = F.shearOrth u' • F.schubertMap (v' - u') := by
    rw [← F.schubertMap_add, add_sub_cancel]
  have hu' : F.schubertMap u' = F.shearOrth u' • F.Lhat :=
    F.schubertMap_eq_shearOrth_smul u'
  rw [hv', hu', smul_mem_quadricAtInfinity_iff, ← F.lem_L0_quadric_iff]

end OppositeFrame

end Papers.arxiv_2301_03707
