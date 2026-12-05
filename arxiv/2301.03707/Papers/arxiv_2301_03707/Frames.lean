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

public import Papers.arxiv_2301_03707.Defs

/-!
# Opposite Frames, Unipotent Shears, Schubert Cell Map, and Fat Thickening

This module formalizes the opposite-frame decomposition $V = \mathrm{span}(e) \oplus
\mathrm{span}(f) \oplus V'$, the unipotent shears $s_{v'} \in GL(V)$, the Schubert cell map
$h : V' \to L^{\mathrm{opp}}$, and the fat thickening $\mathrm{Th}(C) = \bigcup_{L' \in C} Q_{L'}$
from Michael Kapovich and Bernhard Leeb, *Domains of discontinuity of Lorentzian affine group
actions* (`arXiv:2301.03707v1`, L408–522).

## Main declarations

* `Papers.arxiv_2301_03707.OppositeFrame`: normalized opposite isotropic vectors
  $e \in L, f \in \hat{L}$ with $\langle e, f \rangle = 1$.
* `Papers.arxiv_2301_03707.OppositeFrame.shear`: the unipotent shear transformation
  $s_{v'} \in GL(V)$ for $v' \in V'$.
* `Papers.arxiv_2301_03707.OppositeFrame.schubertMap`: the Schubert cell map
  $h : V' \to \mathrm{F}_1$ sending $v' \mapsto s_{v'}(\hat{L}) \in L^{\mathrm{opp}}$.
* `Papers.arxiv_2301_03707.exists_oppositeFrame_of_areOpposite` and
  `Papers.arxiv_2301_03707.exists_oppositeFrame`: existence of normalized opposite frames for
  any opposite pair $(L, \hat{L})$ and for any isotropic line $L \in \mathrm{F}_1$.
* `Papers.arxiv_2301_03707.thickening`: the thickening
  $\mathrm{Th}(C) = \bigcup_{L' \in C} Q_{L'}$.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter
open scoped LinearAlgebra.Projectivization

/-- A normalized frame $(e, f)$ of opposite isotropic vectors in $V = \mathbb{R}^{n+2,2}$ with
$q(e) = 0$, $q(f) = 0$, and $\langle e, f \rangle = 1$, representing opposite isotropic lines
$L = \mathrm{span}(e)$ and $\hat{L} = \mathrm{span}(f)$ (`main.tex`, L410). -/
structure OppositeFrame (n : ℕ) where
  /-- The chosen nonzero isotropic vector $e \in L$. -/
  e : AmbientSpace n
  /-- The chosen nonzero isotropic vector $f \in \hat{L}$. -/
  f : AmbientSpace n
  /-- $e$ is isotropic: $q(e) = 0$. -/
  quadForm_e : quadForm n e = 0
  /-- $f$ is isotropic: $q(f) = 0$. -/
  quadForm_f : quadForm n f = 0
  /-- Pairing normalization $\langle e, f \rangle = 1$ (`main.tex`, L410). -/
  bilinForm_e_f : bilinForm n e f = 1

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

@[simp]
theorem bilinForm_e_e : bilinForm n F.e F.e = 0 := by
  rw [← quadForm_apply_eq_bilinForm_self, F.quadForm_e]

@[simp]
theorem bilinForm_f_f : bilinForm n F.f F.f = 0 := by
  rw [← quadForm_apply_eq_bilinForm_self, F.quadForm_f]

@[simp]
theorem bilinForm_f_e : bilinForm n F.f F.e = 1 := by
  rw [bilinForm_comm, F.bilinForm_e_f]

theorem e_ne_zero : F.e ≠ 0 := by
  intro h
  have h1 := F.bilinForm_e_f
  rw [h, map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

theorem f_ne_zero : F.f ≠ 0 := by
  intro h
  have h1 := F.bilinForm_e_f
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The isotropic line $L = \mathrm{span}(e) \in \mathrm{F}_1$. -/
noncomputable def L : F1 n :=
  F1.mk F.e F.e_ne_zero F.quadForm_e

theorem L_def : F.L = F1.mk F.e F.e_ne_zero F.quadForm_e := by rfl

/-- The opposite isotropic line $\hat{L} = \mathrm{span}(f) \in \mathrm{F}_1$. -/
noncomputable def Lhat : F1 n :=
  F1.mk F.f F.f_ne_zero F.quadForm_f

theorem Lhat_def : F.Lhat = F1.mk F.f F.f_ne_zero F.quadForm_f := by rfl

theorem areOpposite_L_Lhat : AreOpposite F.L F.Lhat := by
  rw [L, Lhat, areOpposite_mk_iff, F.bilinForm_e_f]
  exact one_ne_zero

theorem Lhat_mem_oppositeCell : F.Lhat ∈ OppositeCell F.L := by
  rw [mem_oppositeCell_iff]
  exact F.areOpposite_L_Lhat

/-- The Lorentzian orthogonal complement
$V' = V_{L, \hat{L}} = (\mathrm{span}(e, f))^\perp \subset V$ (`main.tex`, L349, L412). -/
noncomputable def lorentzSubspace : Submodule ℝ (AmbientSpace n) :=
  LorentzSubspace F.L F.Lhat

theorem mem_lorentzSubspace_iff (v : AmbientSpace n) :
    v ∈ F.lorentzSubspace ↔ bilinForm n F.e v = 0 ∧ bilinForm n F.f v = 0 := by
  rw [lorentzSubspace, Papers.arxiv_2301_03707.mem_lorentzSubspace_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ F.e F.e_ne_zero
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ F.f F.f_ne_zero
  rw [L, Lhat, F1.coe_mk, F1.coe_mk, ← ha, ← hb, Units.smul_def, Units.smul_def,
    LinearMap.map_smul₂, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul,
    mul_eq_zero_iff_left a.ne_zero, mul_eq_zero_iff_left b.ne_zero]

@[simp]
theorem bilinForm_e_of_mem {v : AmbientSpace n} (hv : v ∈ F.lorentzSubspace) :
    bilinForm n F.e v = 0 :=
  ((F.mem_lorentzSubspace_iff v).mp hv).1

@[simp]
theorem bilinForm_of_mem_e {v : AmbientSpace n} (hv : v ∈ F.lorentzSubspace) :
    bilinForm n v F.e = 0 := by
  rw [bilinForm_comm, F.bilinForm_e_of_mem hv]

@[simp]
theorem bilinForm_f_of_mem {v : AmbientSpace n} (hv : v ∈ F.lorentzSubspace) :
    bilinForm n F.f v = 0 :=
  ((F.mem_lorentzSubspace_iff v).mp hv).2

@[simp]
theorem bilinForm_of_mem_f {v : AmbientSpace n} (hv : v ∈ F.lorentzSubspace) :
    bilinForm n v F.f = 0 := by
  rw [bilinForm_comm, F.bilinForm_f_of_mem hv]

/-- Orthogonal projection $\pi_{V'} : V \to V'$ onto $V' = (\mathrm{span}(e, f))^\perp$
corresponding to the decomposition $V = \mathrm{span}(e) \oplus \mathrm{span}(f) \oplus V'$
(`main.tex`, L412). -/
noncomputable def projLorentz : AmbientSpace n →ₗ[ℝ] F.lorentzSubspace where
  toFun u :=
    ⟨u - bilinForm n F.f u • F.e - bilinForm n F.e u • F.f, by
      rw [F.mem_lorentzSubspace_iff]
      constructor
      · simp only [map_sub, map_smul, smul_eq_mul, F.bilinForm_e_e, F.bilinForm_e_f]
        ring
      · simp only [map_sub, map_smul, smul_eq_mul, F.bilinForm_f_e, F.bilinForm_f_f]
        ring⟩
  map_add' u v := by
    ext1
    simp only [Submodule.coe_add, map_add, add_smul]
    abel
  map_smul' c u := by
    ext1
    simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul]

@[simp]
theorem coe_projLorentz (u : AmbientSpace n) :
    (F.projLorentz u : AmbientSpace n) =
      u - bilinForm n F.f u • F.e - bilinForm n F.e u • F.f := by rfl

/-- Direct sum decomposition $u = \langle f, u \rangle e + \langle e, u \rangle f + \pi_{V'}(u)$
for $V = \mathrm{span}(e) \oplus \mathrm{span}(f) \oplus V'$ (`main.tex`, L412). -/
theorem decomp_eq (u : AmbientSpace n) :
    u = bilinForm n F.f u • F.e + bilinForm n F.e u • F.f +
      (F.projLorentz u : AmbientSpace n) := by
  simp [coe_projLorentz]

@[simp]
theorem projLorentz_e : F.projLorentz F.e = 0 := by
  ext1
  simp [coe_projLorentz]

@[simp]
theorem projLorentz_f : F.projLorentz F.f = 0 := by
  ext1
  simp [coe_projLorentz, F.bilinForm_e_f]

@[simp]
theorem projLorentz_of_mem (w : F.lorentzSubspace) : F.projLorentz w.1 = w := by
  ext1
  simp [coe_projLorentz, F.bilinForm_e_of_mem w.2, F.bilinForm_f_of_mem w.2]

theorem quadForm_decomp (a b : ℝ) (w : F.lorentzSubspace) :
    quadForm n (a • F.e + b • F.f + w.1) = 2 * a * b + quadForm n w.1 := by
  rw [quadForm_add, quadForm_add, quadForm_smul, quadForm_smul, F.quadForm_e, F.quadForm_f]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    F.bilinForm_e_f, F.bilinForm_e_of_mem w.2, F.bilinForm_f_of_mem w.2]
  ring

/-- The restricted Lorentzian quadratic form $q' = q|_{V'}$ on $V'$ (`main.tex`, L354). -/
noncomputable def lorentzQuadForm : QuadraticForm ℝ F.lorentzSubspace :=
  (quadForm n).comp F.lorentzSubspace.subtype

@[simp]
theorem lorentzQuadForm_apply (w : F.lorentzSubspace) :
    F.lorentzQuadForm w = quadForm n w.1 := by rfl

/-- The linear shear transformation $s_{v'} : V \to V$ associated to $v' \in V'$, defined by
$s_{v'}(e) = e$, $s_{v'}(f) = -\frac{1}{2} q(v') e + f + v'$, and
$s_{v'}(w) = w - \langle v', w \rangle e$ for $w \in V'$ (`main.tex`, L419–428). -/
noncomputable def shearLinearMap (v' : F.lorentzSubspace) :
    AmbientSpace n →ₗ[ℝ] AmbientSpace n where
  toFun u :=
    u + bilinForm n F.e u • v'.1 -
      (bilinForm n v'.1 u + (1 / 2 : ℝ) * bilinForm n F.e u * quadForm n v'.1) • F.e
  map_add' u₁ u₂ := by
    simp only [map_add]
    module
  map_smul' c u := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    module

theorem shearLinearMap_apply (v' : F.lorentzSubspace) (u : AmbientSpace n) :
    F.shearLinearMap v' u =
      u + bilinForm n F.e u • v'.1 -
        (bilinForm n v'.1 u + (1 / 2 : ℝ) * bilinForm n F.e u * quadForm n v'.1) • F.e := by rfl

/-- Item 1 of the shear definition (`main.tex`, L423): $s_{v'}(e) = e$. -/
@[simp]
theorem shearLinearMap_apply_e (v' : F.lorentzSubspace) :
    F.shearLinearMap v' F.e = F.e := by
  simp [shearLinearMap_apply, F.bilinForm_of_mem_e v'.2]

/-- Item 2 of the shear definition (`main.tex`, L425):
$s_{v'}(f) = -\frac{1}{2} q(v') e + f + v'$. -/
@[simp]
theorem shearLinearMap_apply_f (v' : F.lorentzSubspace) :
    F.shearLinearMap v' F.f =
      (-(1 / 2 : ℝ) * quadForm n v'.1) • F.e + F.f + v'.1 := by
  simp only [shearLinearMap_apply, F.bilinForm_e_f, F.bilinForm_of_mem_f v'.2, one_smul,
    zero_add, mul_one, neg_mul, neg_smul]
  abel

/-- Item 3 of the shear definition (`main.tex`, L427):
for $w \in V'$, $s_{v'}(w) = w - \langle v', w \rangle e$. -/
@[simp]
theorem shearLinearMap_apply_mem (v' : F.lorentzSubspace) {w : AmbientSpace n}
    (hw : w ∈ F.lorentzSubspace) :
    F.shearLinearMap v' w = w - bilinForm n v'.1 w • F.e := by
  simp [shearLinearMap_apply, F.bilinForm_e_of_mem hw]

@[simp]
theorem shearLinearMap_zero :
    F.shearLinearMap 0 = LinearMap.id := by
  refine LinearMap.ext fun u ↦ ?_
  simp [shearLinearMap_apply]

theorem shearLinearMap_add (u' v' : F.lorentzSubspace) :
    F.shearLinearMap (u' + v') = (F.shearLinearMap u').comp (F.shearLinearMap v') := by
  refine LinearMap.ext fun u ↦ ?_
  have h1 : bilinForm n F.e (F.shearLinearMap v' u) = bilinForm n F.e u := by
    simp [shearLinearMap_apply, F.bilinForm_e_of_mem v'.2]
  have h2 : bilinForm n u'.1 (F.shearLinearMap v' u) =
      bilinForm n u'.1 u + bilinForm n F.e u * bilinForm n u'.1 v'.1 := by
    simp [shearLinearMap_apply, F.bilinForm_of_mem_e u'.2]
  rw [LinearMap.comp_apply, F.shearLinearMap_apply u' (F.shearLinearMap v' u), h1, h2]
  rw [F.shearLinearMap_apply (u' + v') u, F.shearLinearMap_apply v' u]
  simp only [Submodule.coe_add, map_add, LinearMap.add_apply, quadForm_add]
  module

/-- The shear $s_{v'} \in GL(V)$ as a linear equivalence (`main.tex`, L420). -/
noncomputable def shear (v' : F.lorentzSubspace) :
    AmbientSpace n ≃ₗ[ℝ] AmbientSpace n :=
  LinearEquiv.ofLinearMap (F.shearLinearMap v') (F.shearLinearMap (-v'))
    (by rw [← shearLinearMap_add, add_neg_cancel, shearLinearMap_zero])
    (by rw [← shearLinearMap_add, neg_add_cancel, shearLinearMap_zero])

@[simp]
theorem shear_apply (v' : F.lorentzSubspace) (u : AmbientSpace n) :
    F.shear v' u = F.shearLinearMap v' u := by rfl

@[simp]
theorem shear_symm (v' : F.lorentzSubspace) :
    (F.shear v').symm = F.shear (-v') := by
  ext u
  rfl

@[simp]
theorem shear_zero : F.shear 0 = LinearEquiv.refl ℝ (AmbientSpace n) := by
  ext u
  simp [shear_apply]

theorem shear_add (u' v' : F.lorentzSubspace) :
    F.shear (u' + v') = (F.shear v').trans (F.shear u') := by
  refine LinearEquiv.ext fun u ↦ ?_
  exact LinearMap.congr_fun (F.shearLinearMap_add u' v') u

theorem isOrthogonal_shear (v' : F.lorentzSubspace) :
    IsOrthogonal (F.shear v') := by
  rw [isOrthogonal_iff]
  intro u
  have h1 : quadForm n (u + bilinForm n F.e u • v'.1) =
      quadForm n u + (bilinForm n F.e u) ^ 2 * quadForm n v'.1 +
        2 * bilinForm n F.e u * bilinForm n v'.1 u := by
    rw [quadForm_add, quadForm_smul, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n u v'.1]
    ring
  have h2 : bilinForm n (u + bilinForm n F.e u • v'.1) F.e = bilinForm n F.e u := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      F.bilinForm_of_mem_e v'.2, mul_zero, add_zero, bilinForm_comm]
  simp only [shear_apply, shearLinearMap_apply]
  rw [quadForm_sub, h1, quadForm_smul, F.quadForm_e, mul_zero, add_zero,
    LinearMap.map_smul, smul_eq_mul, h2]
  ring

/-- The shear $s_{v'}$ as an element of the orthogonal group $G = O(V, q)$. -/
noncomputable def shearOrthogonal (v' : F.lorentzSubspace) : OrthogonalGroup n :=
  ⟨F.shear v', (mem_orthogonalGroup_iff _).mpr (F.isOrthogonal_shear v')⟩

/-- The vector $\tilde{h}(v') = s_{v'}(f) = -\frac{1}{2} q(v') e + f + v'$ spanning the line
$h(v') \in L^{\mathrm{opp}}$ (`main.tex`, L448). -/
noncomputable def schubertVec (v' : F.lorentzSubspace) : AmbientSpace n :=
  F.shear v' F.f

theorem schubertVec_def (v' : F.lorentzSubspace) :
    F.schubertVec v' = (-(1 / 2 : ℝ) * quadForm n v'.1) • F.e + F.f + v'.1 :=
  F.shearLinearMap_apply_f v'

@[simp]
theorem bilinForm_e_schubertVec (v' : F.lorentzSubspace) :
    bilinForm n F.e (F.schubertVec v') = 1 := by
  simp [schubertVec_def, F.bilinForm_e_f, F.bilinForm_e_of_mem v'.2]

theorem schubertVec_ne_zero (v' : F.lorentzSubspace) :
    F.schubertVec v' ≠ 0 := by
  intro h
  have h1 := F.bilinForm_e_schubertVec v'
  rw [h, map_zero] at h1
  exact zero_ne_one h1

@[simp]
theorem quadForm_schubertVec (v' : F.lorentzSubspace) :
    quadForm n (F.schubertVec v') = 0 := by
  rw [schubertVec, (isOrthogonal_iff _).mp (F.isOrthogonal_shear v') F.f, F.quadForm_f]

/-- The Schubert cell parameterization $h : V' \to \mathrm{F}_1$ defined by
$h(v') = s_{v'}(\hat{L}) = \mathrm{span}(-\frac{1}{2} q(v') e + f + v')$ (`main.tex`, L448). -/
noncomputable def schubertMap (v' : F.lorentzSubspace) : F1 n :=
  F.shearOrthogonal v' • F.Lhat

theorem schubertMap_eq_mk (v' : F.lorentzSubspace) :
    F.schubertMap v' = F1.mk (F.schubertVec v') (F.schubertVec_ne_zero v')
      (F.quadForm_schubertVec v') := by
  ext1
  rw [schubertMap, orthogonalGroup_smul_def, Lhat, coe_orthogonalActionF1_mk, F1.coe_mk]
  rfl

@[simp]
theorem schubertMap_zero : F.schubertMap 0 = F.Lhat := by
  have h0 : F.shearOrthogonal 0 = 1 := by
    ext1
    exact F.shear_zero
  rw [schubertMap, h0, one_smul]

theorem schubertMap_mem_oppositeCell (v' : F.lorentzSubspace) :
    F.schubertMap v' ∈ OppositeCell F.L := by
  rw [schubertMap_eq_mk, L, mem_oppositeCell_iff, areOpposite_mk_iff,
    F.bilinForm_e_schubertVec v']
  exact one_ne_zero

end OppositeFrame

/-- The standard opposite frame in $V = \mathbb{R}^{n,2}$ with $e = (1, 0, 0, \dots)$ and
$f = (0, 2, 0, \dots)$ satisfying $q(e) = 0$, $q(f) = 0$, and $\langle e, f \rangle = 1$. -/
noncomputable def stdOppositeFrame (n : ℕ) : OppositeFrame n where
  e := EuclideanSpace.single (idxX1 n) 1
  f := EuclideanSpace.single (idxY1 n) 2
  quadForm_e := by
    rw [quadForm_apply]
    simp
  quadForm_f := by
    rw [quadForm_apply]
    simp
  bilinForm_e_f := by
    rw [bilinForm_apply]
    simp

@[simp]
theorem stdOppositeFrame_e (n : ℕ) :
    (stdOppositeFrame n).e = EuclideanSpace.single (idxX1 n) 1 := by rfl

@[simp]
theorem stdOppositeFrame_f (n : ℕ) :
    (stdOppositeFrame n).f = EuclideanSpace.single (idxY1 n) 2 := by rfl

/-- Every pair of opposite isotropic lines $L, \hat{L} \in \mathrm{F}_1$ arises from an
`OppositeFrame` (`main.tex`, L410). -/
theorem exists_oppositeFrame_of_areOpposite {n : ℕ} {L Lhat : F1 n}
    (hopp : AreOpposite L Lhat) :
    ∃ F : OppositeFrame n, F.L = L ∧ F.Lhat = Lhat := by
  have hne : bilinForm n L.1.rep Lhat.1.rep ≠ 0 :=
    (areOpposite_iff_bilinForm_rep_ne_zero L Lhat).mp hopp
  let c : ℝ := (bilinForm n L.1.rep Lhat.1.rep)⁻¹
  let F : OppositeFrame n :=
    { e := L.1.rep
      f := c • Lhat.1.rep
      quadForm_e := L.quadForm_rep
      quadForm_f := by rw [quadForm_smul, Lhat.quadForm_rep, mul_zero]
      bilinForm_e_f := by
        rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hne] }
  refine ⟨F, ?_, ?_⟩
  · ext1
    rw [OppositeFrame.L_def, F1.coe_mk]
    exact L.1.mk_rep
  · ext1
    rw [OppositeFrame.Lhat_def, F1.coe_mk]
    conv_rhs => rw [← Lhat.1.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨c, rfl⟩

/-- Auxiliary operator $J'(v) = (2 v_{y_1}, 2 v_{x_1}, 2 v_{y_2}, 2 v_{x_2}, v_z)$ satisfying
$\langle v, J'(v) \rangle = \|v\|^2$. -/
private noncomputable def dualVec {n : ℕ} (v : AmbientSpace n) : AmbientSpace n :=
  WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl 0 => 2 * v (idxY1 n)
    | Sum.inl 1 => 2 * v (idxX1 n)
    | Sum.inr (Sum.inl 0) => 2 * v (idxY2 n)
    | Sum.inr (Sum.inl 1) => 2 * v (idxX2 n)
    | Sum.inr (Sum.inr i) => v (idxZ n i)

private theorem bilinForm_self_dualVec {n : ℕ} (v : AmbientSpace n) :
    bilinForm n v (dualVec v) =
      v (idxX1 n) ^ 2 + v (idxY1 n) ^ 2 + v (idxX2 n) ^ 2 + v (idxY2 n) ^ 2 +
      ∑ i : Fin n, v (idxZ n i) ^ 2 := by
  simp only [bilinForm_apply, dualVec]
  have hsum : ∑ i : Fin n, v (Sum.inr (Sum.inr i)) * v (Sum.inr (Sum.inr i)) =
      ∑ i : Fin n, v (Sum.inr (Sum.inr i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hsum]
  ring

private theorem bilinForm_self_dualVec_pos {n : ℕ} {v : AmbientSpace n} (hv : v ≠ 0) :
    0 < bilinForm n v (dualVec v) := by
  rw [bilinForm_self_dualVec]
  have hsum_nn : 0 ≤ ∑ i : Fin n, v (idxZ n i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (v (idxZ n i))
  have h_nn : 0 ≤ v (idxX1 n) ^ 2 + v (idxY1 n) ^ 2 + v (idxX2 n) ^ 2 + v (idxY2 n) ^ 2 +
      ∑ i : Fin n, v (idxZ n i) ^ 2 := by
    positivity
  rcases lt_or_eq_of_le h_nn with hlt | heq
  · exact hlt
  · exfalso
    have heq' := heq.symm
    have hx1 : v (idxX1 n) = 0 := by
      nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
        sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
    have hy1 : v (idxY1 n) = 0 := by
      nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
        sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
    have hx2 : v (idxX2 n) = 0 := by
      nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
        sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
    have hy2 : v (idxY2 n) = 0 := by
      nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
        sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
    have hsum : ∑ i : Fin n, v (idxZ n i) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
        sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
    have hz : ∀ i : Fin n, v (idxZ n i) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ sq_nonneg (v (idxZ n j))).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    apply hv
    ext k
    rcases k with (i | (i | i))
    · fin_cases i
      · exact hx1
      · exact hy1
    · fin_cases i
      · exact hx2
      · exact hy2
    · exact hz i

/-- Every isotropic line $L \in \mathrm{F}_1$ has an opposite isotropic line
$\hat{L} \in L^{\mathrm{opp}}$ forming an `OppositeFrame`. -/
theorem exists_oppositeFrame {n : ℕ} (L : F1 n) :
    ∃ F : OppositeFrame n, F.L = L := by
  let e := L.1.rep
  have he : e ≠ 0 := L.1.rep_ne_zero
  have hqe : quadForm n e = 0 := L.quadForm_rep
  let u := dualVec e
  have heu_pos : 0 < bilinForm n e u := bilinForm_self_dualVec_pos he
  have heu : bilinForm n e u ≠ 0 := ne_of_gt heu_pos
  let f := (bilinForm n e u)⁻¹ • (u - (quadForm n u / (2 * bilinForm n e u)) • e)
  have hqf : quadForm n f = 0 := by
    dsimp only [f]
    rw [quadForm_smul, quadForm_sub, quadForm_smul, hqe, mul_zero, add_zero,
      LinearMap.map_smul, smul_eq_mul, bilinForm_comm n u e]
    have : 2 * (quadForm n u / (2 * bilinForm n e u) * bilinForm n e u) = quadForm n u := by
      field_simp
    rw [this, sub_self, mul_zero]
  have hef : bilinForm n e f = 1 := by
    dsimp only [f]
    have hee : bilinForm n e e = 0 := by
      rw [← quadForm_apply_eq_bilinForm_self, hqe]
    rw [LinearMap.map_smul, map_sub, LinearMap.map_smul, hee, smul_zero, sub_zero,
      smul_eq_mul, inv_mul_cancel₀ heu]
  refine ⟨⟨e, f, hqe, hqf, hef⟩, ?_⟩
  ext1
  rw [OppositeFrame.L_def, F1.coe_mk]
  exact L.1.mk_rep

/-- For any subset $C \subset \mathrm{F}_1$, its thickening is
$\mathrm{Th}(C) = \bigcup_{L' \in C} Q_{L'}$ (`main.tex`, L516–519). -/
def thickening {n : ℕ} (C : Set (F1 n)) : Set (F1 n) :=
  ⋃ L' ∈ C, QuadricAtInfinity L'

@[simp]
theorem mem_thickening_iff {n : ℕ} (C : Set (F1 n)) (M : F1 n) :
    M ∈ thickening C ↔ ∃ L' ∈ C, M ∈ QuadricAtInfinity L' := by
  simp [thickening]

theorem subset_thickening {n : ℕ} (C : Set (F1 n)) : C ⊆ thickening C :=
  fun L' hL' ↦ (mem_thickening_iff C L').mpr ⟨L', hL', self_mem_quadricAtInfinity L'⟩

@[simp]
theorem thickening_singleton {n : ℕ} (L : F1 n) :
    thickening ({L} : Set (F1 n)) = QuadricAtInfinity L := by
  ext M
  simp

theorem thickening_mono {n : ℕ} {C₁ C₂ : Set (F1 n)} (h : C₁ ⊆ C₂) :
    thickening C₁ ⊆ thickening C₂ :=
  fun _ hM ↦ by
    rcases (mem_thickening_iff C₁ _).mp hM with ⟨L', hL', hML'⟩
    exact (mem_thickening_iff C₂ _).mpr ⟨L', h hL', hML'⟩

theorem mem_thickening_iff_inter_nonempty {n : ℕ} (C : Set (F1 n)) (M : F1 n) :
    M ∈ thickening C ↔ (QuadricAtInfinity M ∩ C).Nonempty := by
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨L', hL', hML'⟩
    exact ⟨L', (mem_quadricAtInfinity_comm L' M).mp hML', hL'⟩
  · rintro ⟨L', hML', hL'⟩
    exact ⟨L', hL', (mem_quadricAtInfinity_comm M L').mp hML'⟩

end Papers.arxiv_2301_03707
