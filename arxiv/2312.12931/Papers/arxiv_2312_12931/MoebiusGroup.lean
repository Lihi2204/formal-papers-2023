module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.OmegaGeometry
public import Papers.arxiv_2312_12931.PoissonFourierModes
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# The Möbius Group $\mathcal{M}$ of $\Omega$, Normal Form, and Composition Laws

Formalization of the Möbius automorphism group $\mathcal{M} \le \mathrm{Aut}(\Omega)$, its
generators and four-coset normal form, unit-disc and sphere rigid-motion restrictions, and
point-swapping involutions and composition laws from Section 6.1 of Annika Moucha, *Spectral
synthesis of the invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.RiemannSphereAut`, `OmegaAut`, `omegaOrigin`, `omegaInfty`,
  `invOnePointAut`, `inducedOmegaAut`, `omegaMoebiusSubgroup`.
* `Papers.arxiv_2312_12931.omegaRho`, `psiTzw`, `omegaTzw`, `omegaTzwTilde`,
  `moebius_normalForm`, `omegaMoebiusSubgroup_closure_generators`, `unitDiscSymmetry`,
  `psiTzw_neg_conj_mem_specialUnitary`.
* `Papers.arxiv_2312_12931.moebius_fix_origin_iff`, `moebius_swap_origin_infty_iff`,
  `moebius_swap_origin_coe_nonzero_iff`, `moebius_swap_origin_coe_axis_iff`,
  `moebius_swap_origin_infty_axis_iff`, `omegaTzw_comp_omegaRho`, `omegaTzw_comp_omegaTzw`,
  `moebius_invariance_tzw`, `moebius_invariance_tzwTilde`, `moebius_invariance_tzw_tzwTilde`.

## Source correspondence

* `\label{eq:OmegaAutomorphism}` (`l.1206–1219`), `\label{eq:swap}` & disk/sphere remark
  (`l.1234–1281`), `\label{lem:TzwProperties}` & `\label{lem:invarianceonOmega}` (`l.1283–1329`).
* See `Papers/arxiv_2312_12931/README.md` (`## Formalization Notes`) regarding the four-coset
  normal form in `\label{lem:MoebiusGenerators}` (including the omitted swap $\mathcal{S}$).
-/

public section

open Filter Function Matrix Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Automorphisms of $\widehat{\mathbb{C}}$ and the Möbius subgroup $\mathcal{M}$ -/

/-- Group of biholomorphic automorphisms $\mathrm{Aut}(\widehat{\mathbb{C}})$ of the Riemann
sphere. -/
abbrev RiemannSphereAut : Type := OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ

/-- Group of biholomorphic automorphisms $\mathrm{Aut}(\Omega)$ of the domain $\Omega$. -/
abbrev OmegaAut : Type := OmegaDomain ≃ₘ^ω⟮𝓘(ℂ).prod 𝓘(ℂ), 𝓘(ℂ).prod 𝓘(ℂ)⟯ OmegaDomain

private lemma omegaDomain_ext_fst_snd {p q : OmegaDomain}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := OmegaDomain.ext (Prod.ext h1 h2)

private lemma omegaAut_ext {T₁ T₂ : OmegaAut}
    (h1 : ∀ p, (T₁ p).fst = (T₂ p).fst) (h2 : ∀ p, (T₁ p).snd = (T₂ p).snd) : T₁ = T₂ :=
  Diffeomorph.ext fun p ↦ omegaDomain_ext_fst_snd (h1 p) (h2 p)

private lemma mul_ne_one_of_fst_snd_coe {p : OmegaDomain} {z w : ℂ}
    (hz : p.fst = (z : OnePoint ℂ)) (hw : p.snd = (w : OnePoint ℂ)) : z * w ≠ 1 := by
  have hm := p.mem_omegaSet
  rw [show (p : OnePoint ℂ × OnePoint ℂ) = (p.fst, p.snd) from rfl, hz, hw] at hm
  exact mem_omegaSet_coe_coe_iff.mp hm

private lemma one_sub_mul_ne_zero {a b : ℂ} (hab : a * b ≠ 1) : 1 - b * a ≠ 0 :=
  fun h ↦ hab (by linear_combination -h)

private abbrev constSmulSphere (A : GL (Fin 2) ℂ) : RiemannSphereAut :=
  Diffeomorph.constSmul 𝓘(ℂ) ω A
private lemma constSmul_mul (A B : GL (Fin 2) ℂ) :
    constSmulSphere A * constSmulSphere B = constSmulSphere (A * B) := by
  ext x; simp [mul_smul]
private lemma sphereAut_eq_of_gl (A B : GL (Fin 2) ℂ) (c : ℂˣ)
    (h : A = GeneralLinearGroup.scalar (Fin 2) c * B) :
    constSmulSphere A = constSmulSphere B := by
  ext x; simp [h, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

/-- The origin `(0, 0)` in `OmegaDomain`. -/
def omegaOrigin : OmegaDomain := coeProdOmega 0 0 (by simp)
theorem omegaOrigin_def : omegaOrigin = coeProdOmega 0 0 (by simp) := by rw [omegaOrigin]
@[simp] theorem fst_omegaOrigin : omegaOrigin.fst = ((0 : ℂ) : OnePoint ℂ) := by
  rw [omegaOrigin_def, fst_coeProdOmega]
@[simp] theorem snd_omegaOrigin : omegaOrigin.snd = ((0 : ℂ) : OnePoint ℂ) := by
  rw [omegaOrigin_def, snd_coeProdOmega]

/-- The point at infinity `(∞, ∞)` in `OmegaDomain`. -/
def omegaInfty : OmegaDomain :=
  OmegaDomain.mk ((∞ : OnePoint ℂ), (∞ : OnePoint ℂ)) infty_infty_mem_omegaSet
theorem omegaInfty_def :
    omegaInfty = OmegaDomain.mk ((∞ : OnePoint ℂ), (∞ : OnePoint ℂ)) infty_infty_mem_omegaSet := by
  rw [omegaInfty]
@[simp] theorem fst_omegaInfty : omegaInfty.fst = (∞ : OnePoint ℂ) := by
  rw [omegaInfty_def, OmegaDomain.fst_mk]
@[simp] theorem snd_omegaInfty : omegaInfty.snd = (∞ : OnePoint ℂ) := by
  rw [omegaInfty_def, OmegaDomain.snd_mk]

/-- Every point of `OmegaDomain` lies either in $\mathbb{C} \times \mathbb{C}$ or in
$\widehat{\mathbb{C}}^* \times \widehat{\mathbb{C}}^*$. -/
theorem omegaDomain_dichotomy (p : OmegaDomain) :
    (p.fst ≠ (∞ : OnePoint ℂ) ∧ p.snd ≠ (∞ : OnePoint ℂ)) ∨
      (p.fst ≠ ((0 : ℂ) : OnePoint ℂ) ∧ p.snd ≠ ((0 : ℂ) : OnePoint ℂ)) := by
  by_cases h1 : p.fst = (∞ : OnePoint ℂ)
  · exact Or.inr ⟨by rw [h1]; exact OnePoint.infty_ne_coe 0,
      by have hm := p.snd_ne_invOnePoint_fst; rwa [h1, invOnePoint_infty] at hm⟩
  · by_cases h2 : p.snd = (∞ : OnePoint ℂ)
    · exact Or.inr ⟨by have hm := p.fst_ne_invOnePoint_snd; rwa [h2, invOnePoint_infty] at hm,
        by rw [h2]; exact OnePoint.infty_ne_coe 0⟩
    · exact Or.inl ⟨h1, h2⟩

@[simp] theorem omegaSwap_mul_self : (omegaSwap : OmegaAut) * omegaSwap = 1 :=
  omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem omegaSwap_inv : (omegaSwap : OmegaAut)⁻¹ = omegaSwap := Diffeomorph.inv_def _
@[simp] theorem omegaFlip_mul_self : (omegaFlip : OmegaAut) * omegaFlip = 1 :=
  omegaAut_ext (fun _ ↦ invOnePoint_invOnePoint _) (fun _ ↦ invOnePoint_invOnePoint _)
@[simp] theorem omegaFlip_inv : (omegaFlip : OmegaAut)⁻¹ = omegaFlip := Diffeomorph.inv_def _
theorem omegaSwap_mul_omegaFlip : (omegaSwap : OmegaAut) * omegaFlip = omegaFlip * omegaSwap :=
  omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem omegaSwap_omegaOrigin : omegaSwap omegaOrigin = omegaOrigin :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
@[simp] theorem omegaSwap_omegaInfty : omegaSwap omegaInfty = omegaInfty :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
@[simp] theorem omegaFlip_omegaOrigin : omegaFlip omegaOrigin = omegaInfty :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
@[simp] theorem omegaFlip_omegaInfty : omegaFlip omegaInfty = omegaOrigin :=
  omegaDomain_ext_fst_snd (by simp) (by simp)

/-- Reciprocal `z ↦ 1 / z` as an element of `RiemannSphereAut`. -/
def invOnePointAut : RiemannSphereAut where
  toFun := invOnePoint; invFun := invOnePoint
  left_inv := invOnePoint_invOnePoint; right_inv := invOnePoint_invOnePoint
  contMDiff_toFun := contMDiff_invOnePoint; contMDiff_invFun := contMDiff_invOnePoint
@[simp] theorem invOnePointAut_apply (x : OnePoint ℂ) : invOnePointAut x = invOnePoint x := by
  rw [invOnePointAut]; rfl
@[simp] theorem invOnePointAut_mul_self : invOnePointAut * invOnePointAut = 1 :=
  Diffeomorph.ext invOnePoint_invOnePoint
@[simp] theorem invOnePointAut_inv : invOnePointAut⁻¹ = invOnePointAut :=
  Diffeomorph.ext fun _ ↦ rfl
private def localInvOnePointGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, (1 : ℂ)], ![1, 0]]) (by simp)
private lemma localInvOnePointGL_smul (x : OnePoint ℂ) :
    localInvOnePointGL • x = invOnePoint x := by
  induction x using OnePoint.rec with
  | infty => simp [localInvOnePointGL, smul_infty_eq_ite]
  | coe z => by_cases hz : z = 0 <;> simp [localInvOnePointGL, smul_some_eq_ite, hz]
private lemma invOnePointAut_eq_constSmul :
    invOnePointAut = constSmulSphere localInvOnePointGL := by
  ext x; rw [invOnePointAut_apply, ← localInvOnePointGL_smul]; simp

/-- Any biholomorphic automorphism `ψ` of $\widehat{\mathbb{C}}$ preserves `omegaSet` via
`(z, w) ↦ (ψ z, 1 / ψ (1 / w))`. -/
theorem mem_omegaSet_induced (ψ : RiemannSphereAut) {z w : OnePoint ℂ} (h : (z, w) ∈ omegaSet) :
    (ψ z, invOnePoint (ψ (invOnePoint w))) ∈ omegaSet := by
  rw [mem_omegaSet_iff] at h ⊢
  exact fun heq ↦ h (by rw [← ψ.injective (invOnePoint_inj.mp heq), invOnePoint_invOnePoint])

private lemma contMDiff_induced_aux (ψ : RiemannSphereAut) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : OmegaDomain ↦ (ψ p.fst, invOnePoint (ψ (invOnePoint p.snd)))) :=
  (ψ.contMDiff.comp OmegaDomain.contMDiff_fst).prodMk (contMDiff_invOnePoint.comp
    (ψ.contMDiff.comp (contMDiff_invOnePoint.comp OmegaDomain.contMDiff_snd)))

/-- Automorphism $T_\psi(z, w) = (\psi(z), 1 / \psi(1 / w))$ of $\Omega$ induced by
`ψ : RiemannSphereAut`. -/
def inducedOmegaAut (ψ : RiemannSphereAut) : OmegaAut where
  toFun p := OmegaDomain.mk (ψ p.fst, invOnePoint (ψ (invOnePoint p.snd)))
    (mem_omegaSet_induced ψ p.mem_omegaSet)
  invFun p := OmegaDomain.mk (ψ⁻¹ p.fst, invOnePoint (ψ⁻¹ (invOnePoint p.snd)))
    (mem_omegaSet_induced ψ⁻¹ p.mem_omegaSet)
  left_inv p := omegaDomain_ext_fst_snd (ψ.symm_apply_apply p.fst)
    (by simp [Diffeomorph.inv_apply, invOnePoint_invOnePoint])
  right_inv p := omegaDomain_ext_fst_snd (ψ.apply_symm_apply p.fst)
    (by simp [Diffeomorph.inv_apply, invOnePoint_invOnePoint])
  contMDiff_toFun := OmegaDomain.contMDiff_val_comp_iff.mp (contMDiff_induced_aux ψ)
  contMDiff_invFun := OmegaDomain.contMDiff_val_comp_iff.mp (contMDiff_induced_aux ψ⁻¹)

@[simp] theorem inducedOmegaAut_apply (ψ : RiemannSphereAut) (p : OmegaDomain) :
    (inducedOmegaAut ψ p : OnePoint ℂ × OnePoint ℂ) =
      (ψ p.fst, invOnePoint (ψ (invOnePoint p.snd))) := by rw [inducedOmegaAut]; rfl
@[simp] theorem fst_inducedOmegaAut (ψ : RiemannSphereAut) (p : OmegaDomain) :
    (inducedOmegaAut ψ p).fst = ψ p.fst := by rw [inducedOmegaAut]; rfl
@[simp] theorem snd_inducedOmegaAut (ψ : RiemannSphereAut) (p : OmegaDomain) :
    (inducedOmegaAut ψ p).snd = invOnePoint (ψ (invOnePoint p.snd)) := by rw [inducedOmegaAut]; rfl
@[simp] theorem inducedOmegaAut_one : inducedOmegaAut 1 = 1 :=
  omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ invOnePoint_invOnePoint _)
theorem inducedOmegaAut_mul (ψ₁ ψ₂ : RiemannSphereAut) :
    inducedOmegaAut (ψ₁ * ψ₂) = inducedOmegaAut ψ₁ * inducedOmegaAut ψ₂ :=
  omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ by simp [invOnePoint_invOnePoint])
@[simp] theorem inducedOmegaAut_inv (ψ : RiemannSphereAut) :
    inducedOmegaAut ψ⁻¹ = (inducedOmegaAut ψ)⁻¹ := omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem inducedOmegaAut_invOnePointAut : inducedOmegaAut invOnePointAut = omegaFlip * omegaSwap :=
  omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ by simp [invOnePoint_invOnePoint])
theorem omegaSwap_mul_inducedOmegaAut_mul_omegaSwap (ψ : RiemannSphereAut) :
    omegaSwap * inducedOmegaAut ψ * omegaSwap =
      inducedOmegaAut (invOnePointAut * ψ * invOnePointAut) :=
  omegaAut_ext (fun _ ↦ rfl) (fun _ ↦ by simp [invOnePoint_invOnePoint])
theorem omegaSwap_mul_inducedOmegaAut (ψ : RiemannSphereAut) :
    omegaSwap * inducedOmegaAut ψ =
      inducedOmegaAut (invOnePointAut * ψ * invOnePointAut) * omegaSwap := by
  rw [← omegaSwap_mul_inducedOmegaAut_mul_omegaSwap, mul_assoc, omegaSwap_mul_self, mul_one]
theorem omegaFlip_mul_inducedOmegaAut (ψ : RiemannSphereAut) :
    omegaFlip * inducedOmegaAut ψ = inducedOmegaAut ψ * omegaFlip :=
  omegaAut_ext (fun _ ↦ by simp [invOnePoint_invOnePoint])
    (fun _ ↦ by simp [invOnePoint_invOnePoint])

theorem inducedOmegaAut_ne_mul_omegaSwap (ψ₁ ψ₂ : RiemannSphereAut) :
    inducedOmegaAut ψ₁ ≠ inducedOmegaAut ψ₂ * omegaSwap := fun h ↦ by
  have hp0 := congrArg (fun T : OmegaAut ↦ (T (coeProdOmega 0 0 (by simp))).fst) h
  have hp1 := congrArg (fun T : OmegaAut ↦ (T (coeProdOmega 1 0 (by simp))).fst) h
  simp only [Diffeomorph.mul_apply, fst_inducedOmegaAut, fst_omegaSwap, fst_coeProdOmega,
    snd_coeProdOmega] at hp0 hp1
  exact zero_ne_one (OnePoint.coe_eq_coe.mp (ψ₁.injective (hp0.trans hp1.symm)))

/-- The Möbius subgroup $\mathcal{M} \le \mathrm{Aut}(\Omega)$ generated by induced automorphisms
$T_\psi$ and coordinate swap $\mathcal{S}$. -/
def omegaMoebiusSubgroup : Subgroup OmegaAut where
  carrier := {T : OmegaAut |
    ∃ ψ : RiemannSphereAut, T = inducedOmegaAut ψ ∨ T = inducedOmegaAut ψ * omegaSwap}
  one_mem' := ⟨1, Or.inl inducedOmegaAut_one.symm⟩
  mul_mem' := by
    rintro T₁ T₂ ⟨ψ₁, rfl | rfl⟩ ⟨ψ₂, rfl | rfl⟩
    · exact ⟨ψ₁ * ψ₂, Or.inl (inducedOmegaAut_mul ψ₁ ψ₂).symm⟩
    · exact ⟨ψ₁ * ψ₂, Or.inr (by rw [inducedOmegaAut_mul, mul_assoc])⟩
    · exact ⟨ψ₁ * (invOnePointAut * ψ₂ * invOnePointAut), Or.inr (by
        rw [inducedOmegaAut_mul, mul_assoc (inducedOmegaAut ψ₁), omegaSwap_mul_inducedOmegaAut,
          ← mul_assoc])⟩
    · exact ⟨ψ₁ * (invOnePointAut * ψ₂ * invOnePointAut), Or.inl (by
        rw [inducedOmegaAut_mul, ← omegaSwap_mul_inducedOmegaAut_mul_omegaSwap]; group)⟩
  inv_mem' := by
    rintro T ⟨ψ, rfl | rfl⟩
    · exact ⟨ψ⁻¹, Or.inl (inducedOmegaAut_inv ψ).symm⟩
    · exact ⟨invOnePointAut * ψ⁻¹ * invOnePointAut, Or.inr (by
        rw [_root_.mul_inv_rev, omegaSwap_inv, ← inducedOmegaAut_inv,
          omegaSwap_mul_inducedOmegaAut])⟩

@[simp] theorem mem_omegaMoebiusSubgroup_iff {T : OmegaAut} :
    T ∈ omegaMoebiusSubgroup ↔
      ∃ ψ : RiemannSphereAut, T = inducedOmegaAut ψ ∨ T = inducedOmegaAut ψ * omegaSwap := Iff.rfl
theorem inducedOmegaAut_mem_omegaMoebiusSubgroup (ψ : RiemannSphereAut) :
    inducedOmegaAut ψ ∈ omegaMoebiusSubgroup := ⟨ψ, Or.inl rfl⟩
theorem omegaSwap_mem_omegaMoebiusSubgroup : omegaSwap ∈ omegaMoebiusSubgroup :=
  ⟨1, Or.inr (by simp)⟩
theorem omegaFlip_mem_omegaMoebiusSubgroup : omegaFlip ∈ omegaMoebiusSubgroup :=
  ⟨invOnePointAut, Or.inr (by
    rw [inducedOmegaAut_invOnePointAut, mul_assoc, omegaSwap_mul_self, mul_one])⟩

/-- `omegaFlip` lies in the center of `omegaMoebiusSubgroup`. -/
theorem omegaFlip_mul_comm_of_mem_moebius {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    omegaFlip * T = T * omegaFlip := by
  rcases hT with ⟨ψ, rfl | rfl⟩
  · exact omegaFlip_mul_inducedOmegaAut ψ
  · rw [← mul_assoc, omegaFlip_mul_inducedOmegaAut, mul_assoc, ← omegaSwap_mul_omegaFlip,
      ← mul_assoc]

/-! ### 2. Generators $\varrho_\gamma, T_{z,w}, \widetilde{T}_{z,w}$, normal form, and remarks -/

private def scaleGL (c : ℂˣ) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(c : ℂ), 0], ![0, 1]]) (by simp [c.ne_zero])

/-- Scaling `z ↦ γ * z` as an element of `RiemannSphereAut`. -/
def scaleOnePointAut (γ : ℂˣ) : RiemannSphereAut := Diffeomorph.constSmul 𝓘(ℂ) ω (scaleGL γ)
@[simp] theorem scaleOnePointAut_apply (γ : ℂˣ) (x : OnePoint ℂ) :
    scaleOnePointAut γ x = scaleOnePoint γ x := by
  induction x using OnePoint.rec <;>
    simp [scaleOnePointAut, scaleGL, smul_infty_eq_ite, smul_some_eq_ite]

/-- Biholomorphic scaling $\varrho_\gamma(u, v) = (\gamma u, \gamma^{-1} v)$ in `OmegaAut`. -/
def omegaRho (γ : ℂˣ) : OmegaAut := omegaScale γ
theorem omegaRho_def (γ : ℂˣ) : omegaRho γ = omegaScale γ := by rw [omegaRho]
theorem omegaRho_eq_omegaScale (γ : ℂˣ) : omegaRho γ = omegaScale γ := omegaRho_def γ
@[simp] theorem fst_omegaRho (γ : ℂˣ) (p : OmegaDomain) :
    (omegaRho γ p).fst = scaleOnePoint γ p.fst := by rw [omegaRho_def, fst_omegaScale]
@[simp] theorem snd_omegaRho (γ : ℂˣ) (p : OmegaDomain) :
    (omegaRho γ p).snd = scaleOnePoint γ⁻¹ p.snd := by rw [omegaRho_def, snd_omegaScale]
theorem inducedOmegaAut_scaleOnePointAut (γ : ℂˣ) :
    inducedOmegaAut (scaleOnePointAut γ) = omegaRho γ := by
  refine omegaAut_ext (fun _ ↦ by simp) fun p ↦ ?_
  simp only [snd_inducedOmegaAut, snd_omegaRho]; generalize p.snd = y
  induction y using OnePoint.rec with
  | infty => simp
  | coe w =>
    by_cases hw : w = 0
    · subst hw; simp
    · rw [invOnePoint_coe hw, scaleOnePointAut_apply, scaleOnePoint_coe,
        invOnePoint_coe (mul_ne_zero γ.ne_zero (inv_ne_zero hw)), scaleOnePoint_coe]
      simp [mul_comm]
theorem omegaRho_one : omegaRho 1 = 1 := omegaAut_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
theorem omegaRho_mul (γ₁ γ₂ : ℂˣ) : omegaRho (γ₁ * γ₂) = omegaRho γ₁ * omegaRho γ₂ :=
  omegaAut_ext (fun _ ↦ by simp) (fun _ ↦ by simp [mul_comm])
theorem omegaRho_inv (γ : ℂˣ) : (omegaRho γ)⁻¹ = omegaRho γ⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← omegaRho_mul, mul_inv_cancel, omegaRho_one])
theorem omegaRho_mem_omegaMoebiusSubgroup (γ : ℂˣ) : omegaRho γ ∈ omegaMoebiusSubgroup :=
  ⟨scaleOnePointAut γ, Or.inl (inducedOmegaAut_scaleOnePointAut γ).symm⟩
@[simp] theorem omegaRho_omegaOrigin (γ : ℂˣ) : omegaRho γ omegaOrigin = omegaOrigin :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
@[simp] theorem omegaRho_omegaInfty (γ : ℂˣ) : omegaRho γ omegaInfty = omegaInfty :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
theorem omegaSwap_mul_omegaRho (γ : ℂˣ) : omegaSwap * omegaRho γ = omegaRho γ⁻¹ * omegaSwap :=
  omegaAut_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
theorem omegaFlip_mul_omegaRho (γ : ℂˣ) : omegaFlip * omegaRho γ = omegaRho γ * omegaFlip :=
  omegaFlip_mul_comm_of_mem_moebius (omegaRho_mem_omegaMoebiusSubgroup γ)

private def tzwGL (z w : ℂ) (hzw : z * w ≠ 1) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(-1 : ℂ), z], ![-w, 1]]) (by
    simp only [det_fin_two_of, mul_one, mul_neg, sub_neg_eq_add]
    exact fun h ↦ hzw (by linear_combination h))
private lemma tzwGL_sq_eq_scalar (z w : ℂ) (hzw : z * w ≠ 1) :
    tzwGL z w hzw * tzwGL z w hzw =
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (1 - z * w) (sub_ne_zero.mpr hzw.symm)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tzwGL] <;> ring
private lemma localInvOnePointGL_mul_tzwGL_mul (z w : ℂ) (hzw : z * w ≠ 1) :
    localInvOnePointGL * tzwGL z w hzw * localInvOnePointGL =
      GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * tzwGL w z (by rwa [mul_comm]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [localInvOnePointGL, tzwGL]

/-- Self-inverse Möbius transformation $\psi_{z, w}(u) = (z - u) / (1 - w u)$ on `OnePoint ℂ`
for `z * w ≠ 1`. -/
def psiTzw (z w : ℂ) (hzw : z * w ≠ 1) : RiemannSphereAut :=
  Diffeomorph.constSmul 𝓘(ℂ) ω (tzwGL z w hzw)
private lemma psiTzw_eq_smul (z w : ℂ) (hzw : z * w ≠ 1) (x : OnePoint ℂ) :
    psiTzw z w hzw x = tzwGL z w hzw • x := by simp [psiTzw]
/-- `psiTzw z w hzw` acts on `OnePoint ℂ` by a `GL (Fin 2) ℂ` fractional linear matrix. -/
theorem psiTzw_exists_gl (z w : ℂ) (hzw : z * w ≠ 1) :
    ∃ g : GL (Fin 2) ℂ, ∀ x : OnePoint ℂ, psiTzw z w hzw x = g • x :=
  ⟨tzwGL z w hzw, psiTzw_eq_smul z w hzw⟩
theorem psiTzw_coe_of_ne (z w : ℂ) (hzw : z * w ≠ 1) {u : ℂ} (hu : 1 - w * u ≠ 0) :
    psiTzw z w hzw (u : OnePoint ℂ) = (((z - u) / (1 - w * u) : ℂ) : OnePoint ℂ) := by
  rw [psiTzw_eq_smul, smul_some_eq_ite]
  simp only [tzwGL, GeneralLinearGroup.val_mkOfDetNeZero, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, empty_val', neg_mul, neg_add_eq_sub, hu, ↓reduceIte]
  congr 1; ring
theorem psiTzw_coe_of_eq (z w : ℂ) (hzw : z * w ≠ 1) {u : ℂ} (hu : 1 - w * u = 0) :
    psiTzw z w hzw (u : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  have hden : -(w * u) + 1 = 0 := by linear_combination hu
  rw [psiTzw_eq_smul, smul_some_eq_ite]; simp [tzwGL, hden]
theorem psiTzw_infty (z w : ℂ) (hzw : z * w ≠ 1) :
    psiTzw z w hzw (∞ : OnePoint ℂ) = invOnePoint (w : OnePoint ℂ) := by
  rw [psiTzw_eq_smul, smul_infty_eq_ite]
  by_cases hw : w = 0
  · subst hw; simp [tzwGL]
  · simp [tzwGL, hw, invOnePoint_coe hw]
@[simp] theorem psiTzw_zero (z w : ℂ) (hzw : z * w ≠ 1) :
    psiTzw z w hzw ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) := by
  rw [psiTzw_coe_of_ne z w hzw (by simp)]; simp
@[simp] theorem psiTzw_mul_self (z w : ℂ) (hzw : z * w ≠ 1) :
    psiTzw z w hzw * psiTzw z w hzw = 1 := by
  rw [psiTzw, constSmul_mul, sphereAut_eq_of_gl _ 1 _ (by rw [tzwGL_sq_eq_scalar, mul_one])]
  ext x; simp
@[simp] theorem psiTzw_self (z w : ℂ) (hzw : z * w ≠ 1) :
    psiTzw z w hzw (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  have h := congrArg (fun f : RiemannSphereAut ↦ f ((0 : ℂ) : OnePoint ℂ)) (psiTzw_mul_self z w hzw)
  rwa [Diffeomorph.mul_apply, psiTzw_zero, Diffeomorph.one_apply] at h
@[simp] theorem psiTzw_inv (z w : ℂ) (hzw : z * w ≠ 1) : (psiTzw z w hzw)⁻¹ = psiTzw z w hzw :=
  inv_eq_of_mul_eq_one_right (psiTzw_mul_self z w hzw)
theorem invOnePointAut_mul_psiTzw_mul_invOnePointAut (z w : ℂ) (hzw : z * w ≠ 1) :
    invOnePointAut * psiTzw z w hzw * invOnePointAut = psiTzw w z (by rwa [mul_comm]) := by
  rw [invOnePointAut_eq_constSmul, psiTzw, psiTzw, constSmul_mul, constSmul_mul]
  exact sphereAut_eq_of_gl _ _ (-1) (localInvOnePointGL_mul_tzwGL_mul z w hzw)

/-- Distinguished involutive generator
$T_{z, w}(u, v) = \left(\frac{z - u}{1 - w u}, \frac{w - v}{1 - z v}\right)$ of $\mathcal{M}$
for $(z, w) \in \Omega \cap (\mathbb{C} \times \mathbb{C})$. -/
def omegaTzw (z w : ℂ) (hzw : z * w ≠ 1) : OmegaAut := inducedOmegaAut (psiTzw z w hzw)
theorem omegaTzw_def (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaTzw z w hzw = inducedOmegaAut (psiTzw z w hzw) := by rw [omegaTzw]
@[simp] theorem fst_omegaTzw (z w : ℂ) (hzw : z * w ≠ 1) (p : OmegaDomain) :
    (omegaTzw z w hzw p).fst = psiTzw z w hzw p.fst := by rw [omegaTzw_def, fst_inducedOmegaAut]
@[simp] theorem snd_omegaTzw (z w : ℂ) (hzw : z * w ≠ 1) (p : OmegaDomain) :
    (omegaTzw z w hzw p).snd = psiTzw w z (by rwa [mul_comm]) p.snd := by
  rw [omegaTzw_def, snd_inducedOmegaAut, ← invOnePointAut_mul_psiTzw_mul_invOnePointAut z w hzw]
  simp
theorem omegaTzw_coeProd_of_ne (z w : ℂ) (hzw : z * w ≠ 1) {u v : ℂ} (huv : u * v ≠ 1)
    (hu : 1 - w * u ≠ 0) (hv : 1 - z * v ≠ 0) :
    (omegaTzw z w hzw (coeProdOmega u v huv) : OnePoint ℂ × OnePoint ℂ) =
      ((((z - u) / (1 - w * u) : ℂ) : OnePoint ℂ),
        (((w - v) / (1 - z * v) : ℂ) : OnePoint ℂ)) :=
  Prod.ext
    (by
      change (omegaTzw z w hzw (coeProdOmega u v huv)).fst = _
      rw [fst_omegaTzw, fst_coeProdOmega, psiTzw_coe_of_ne z w hzw hu])
    (by
      change (omegaTzw z w hzw (coeProdOmega u v huv)).snd = _
      rw [snd_omegaTzw, snd_coeProdOmega, psiTzw_coe_of_ne w z (by rwa [mul_comm]) hv])
theorem omegaTzw_mem_omegaMoebiusSubgroup (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaTzw z w hzw ∈ omegaMoebiusSubgroup := inducedOmegaAut_mem_omegaMoebiusSubgroup _
@[simp] theorem omegaTzw_mul_self (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaTzw z w hzw * omegaTzw z w hzw = 1 := by
  rw [omegaTzw_def, ← inducedOmegaAut_mul, psiTzw_mul_self, inducedOmegaAut_one]
@[simp] theorem omegaTzw_inv (z w : ℂ) (hzw : z * w ≠ 1) :
    (omegaTzw z w hzw)⁻¹ = omegaTzw z w hzw :=
  inv_eq_of_mul_eq_one_right (omegaTzw_mul_self z w hzw)
@[simp] theorem omegaTzw_omegaOrigin (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaTzw z w hzw omegaOrigin = coeProdOmega z w hzw :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
@[simp] theorem omegaTzw_self (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaTzw z w hzw (coeProdOmega z w hzw) = omegaOrigin :=
  omegaDomain_ext_fst_snd (by simp) (by simp)
@[simp] theorem omegaTzw_omegaInfty (z w : ℂ) (hzw : z * w ≠ 1) :
    (omegaTzw z w hzw omegaInfty : OnePoint ℂ × OnePoint ℂ) =
      (invOnePoint (w : OnePoint ℂ), invOnePoint (z : OnePoint ℂ)) :=
  Prod.ext
    (by
      change (omegaTzw z w hzw omegaInfty).fst = _
      rw [fst_omegaTzw, fst_omegaInfty, psiTzw_infty])
    (by
      change (omegaTzw z w hzw omegaInfty).snd = _
      rw [snd_omegaTzw, snd_omegaInfty, psiTzw_infty])
theorem omegaSwap_mul_omegaTzw_mul_omegaSwap (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaSwap * omegaTzw z w hzw * omegaSwap = omegaTzw w z (by rwa [mul_comm]) := by
  rw [omegaTzw_def, omegaTzw_def, omegaSwap_mul_inducedOmegaAut_mul_omegaSwap,
    invOnePointAut_mul_psiTzw_mul_invOnePointAut]
theorem omegaTzw_zero_zero : omegaTzw 0 0 (by simp) = omegaRho (-1) := by
  have heq : psiTzw 0 0 (by simp) = scaleOnePointAut (-1) := by
    ext x; induction x using OnePoint.rec with
    | infty => simp [psiTzw_infty]
    | coe u => rw [psiTzw_coe_of_ne 0 0 (by simp) (by simp)]; simp
  rw [omegaTzw_def, heq, inducedOmegaAut_scaleOnePointAut]

/-- In the inverted chart around `(∞, ∞)`, `invChart w * invChart z ≠ 1` whenever `(z, w) ∈ Ω`
has nonzero coordinates. -/
theorem invChart_snd_mul_fst_ne_one {z w : OnePoint ℂ}
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) : OnePoint.invChart w * OnePoint.invChart z ≠ 1 := by
  rw [mul_comm]; exact invChart_fst_mul_snd_ne_one (p := OmegaDomain.mk (z, w) hzw) hz hw

/-- Dual involutive generator $\widetilde{T}_{z, w} = T_{\mathcal{F}(z, w)} \circ \mathcal{F}$
for $(z, w) \in \Omega \cap (\widehat{\mathbb{C}}^* \times \widehat{\mathbb{C}}^*)$. -/
def omegaTzwTilde (z w : OnePoint ℂ) (hz : z ≠ ((0 : ℂ) : OnePoint ℂ))
    (hw : w ≠ ((0 : ℂ) : OnePoint ℂ)) (hzw : (z, w) ∈ omegaSet) : OmegaAut :=
  omegaTzw (OnePoint.invChart w) (OnePoint.invChart z)
    (invChart_snd_mul_fst_ne_one hz hw hzw) * omegaFlip
theorem omegaTzwTilde_def (z w : OnePoint ℂ) (hz : z ≠ ((0 : ℂ) : OnePoint ℂ))
    (hw : w ≠ ((0 : ℂ) : OnePoint ℂ)) (hzw : (z, w) ∈ omegaSet) :
    omegaTzwTilde z w hz hw hzw =
      omegaTzw (OnePoint.invChart w) (OnePoint.invChart z)
        (invChart_snd_mul_fst_ne_one hz hw hzw) * omegaFlip := by rw [omegaTzwTilde]
theorem omegaTzwTilde_mem_omegaMoebiusSubgroup (z w : OnePoint ℂ)
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) : omegaTzwTilde z w hz hw hzw ∈ omegaMoebiusSubgroup :=
  omegaMoebiusSubgroup.mul_mem (omegaTzw_mem_omegaMoebiusSubgroup _ _ _)
    omegaFlip_mem_omegaMoebiusSubgroup
@[simp] theorem omegaTzwTilde_mul_self (z w : OnePoint ℂ)
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) :
    omegaTzwTilde z w hz hw hzw * omegaTzwTilde z w hz hw hzw = 1 := by
  rw [omegaTzwTilde_def]
  have hcomm := omegaFlip_mul_comm_of_mem_moebius
    (omegaTzw_mem_omegaMoebiusSubgroup _ _ (invChart_snd_mul_fst_ne_one hz hw hzw))
  rw [mul_assoc, ← mul_assoc omegaFlip, hcomm, mul_assoc _ omegaFlip,
    ← mul_assoc _ _ (omegaFlip * omegaFlip), omegaFlip_mul_self, mul_one, omegaTzw_mul_self]
@[simp] theorem omegaTzwTilde_inv (z w : OnePoint ℂ)
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) :
    (omegaTzwTilde z w hz hw hzw)⁻¹ = omegaTzwTilde z w hz hw hzw :=
  inv_eq_of_mul_eq_one_right (omegaTzwTilde_mul_self z w hz hw hzw)

private lemma invOnePoint_eq_coe_invChart {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    invOnePoint x = ((OnePoint.invChart x : ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => rw [invOnePoint_coe (fun h ↦ hx (by simp [h])), OnePoint.invChart_coe]
/-- Evaluation of `omegaFlip` on `Ω ∩ (ℂ^* × ℂ^*)` as an affine chart point. -/
theorem omegaFlip_mk_eq_coeProd {z w : OnePoint ℂ}
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) :
    omegaFlip (OmegaDomain.mk (z, w) hzw) =
      coeProdOmega (OnePoint.invChart w) (OnePoint.invChart z)
        (invChart_snd_mul_fst_ne_one hz hw hzw) :=
  omegaDomain_ext_fst_snd (invOnePoint_eq_coe_invChart hw) (invOnePoint_eq_coe_invChart hz)

@[simp] theorem omegaTzwTilde_self (z w : OnePoint ℂ)
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) :
    omegaTzwTilde z w hz hw hzw (OmegaDomain.mk (z, w) hzw) = omegaOrigin := by
  rw [omegaTzwTilde_def, Diffeomorph.mul_apply, omegaFlip_mk_eq_coeProd hz hw hzw, omegaTzw_self]
@[simp] theorem omegaTzwTilde_omegaOrigin (z w : OnePoint ℂ)
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) :
    omegaTzwTilde z w hz hw hzw omegaOrigin = OmegaDomain.mk (z, w) hzw := by
  have h := congrArg (fun T : OmegaAut ↦ T (OmegaDomain.mk (z, w) hzw))
    (omegaTzwTilde_mul_self z w hz hw hzw)
  rwa [Diffeomorph.mul_apply, omegaTzwTilde_self, Diffeomorph.one_apply] at h

/-- An induced automorphism `inducedOmegaAut ψ` fixes `(0, 0)` iff it is a scaling `omegaRho γ`. -/
theorem inducedOmegaAut_fix_origin_iff (ψ : RiemannSphereAut) :
    inducedOmegaAut ψ omegaOrigin = omegaOrigin ↔ ∃ γ : ℂˣ, inducedOmegaAut ψ = omegaRho γ := by
  refine ⟨fun h ↦ ?_, fun ⟨γ, hγ⟩ ↦ by rw [hγ, omegaRho_omegaOrigin]⟩
  have h1 := congrArg OmegaDomain.fst h; have h2 := congrArg OmegaDomain.snd h
  simp only [fst_inducedOmegaAut, snd_inducedOmegaAut, fst_omegaOrigin, snd_omegaOrigin,
    invOnePoint_zero, invOnePoint_eq_zero_iff] at h1 h2
  obtain ⟨a, b, ha, hab⟩ := ψ.exists_apply_coe_eq_mul_add (by simp) h2
  have hb : b = 0 := by simpa using (hab 0).symm.trans h1
  refine ⟨Units.mk0 a ha, ?_⟩
  rw [← inducedOmegaAut_scaleOnePointAut]; congr 1; ext x
  induction x using OnePoint.rec with
  | infty => simpa using h2
  | coe z => simp [hab, hb]

/-- Characterization of the stabilizer of `(0, 0)` in `omegaMoebiusSubgroup`. -/
theorem moebius_fix_origin_iff {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    T omegaOrigin = omegaOrigin ↔ ∃ γ : ℂˣ, T = omegaRho γ ∨ T = omegaRho γ * omegaSwap := by
  refine ⟨fun h0 ↦ ?_, fun ⟨γ, hγ⟩ ↦ by rcases hγ with rfl | rfl <;> simp⟩
  rcases hT with ⟨ψ, rfl | rfl⟩
  · obtain ⟨γ, hγ⟩ := (inducedOmegaAut_fix_origin_iff ψ).mp h0; exact ⟨γ, Or.inl hγ⟩
  · obtain ⟨γ, hγ⟩ := (inducedOmegaAut_fix_origin_iff ψ).mp (by
      simpa [Diffeomorph.mul_apply] using h0)
    exact ⟨γ, Or.inr (by rw [hγ])⟩

/-- Every induced automorphism `inducedOmegaAut ψ` lies in the first or fourth coset of
$\varrho_\gamma \circ T_{z, w}$. -/
theorem inducedOmegaAut_eq_normalForm (ψ : RiemannSphereAut) :
    ∃ (z w : ℂ) (hzw : z * w ≠ 1) (γ : ℂˣ),
      inducedOmegaAut ψ = omegaRho γ * omegaTzw z w hzw ∨
        inducedOmegaAut ψ = omegaRho γ * omegaTzw z w hzw * omegaFlip * omegaSwap := by
  let p : OmegaDomain := (inducedOmegaAut ψ)⁻¹ omegaOrigin
  rcases omegaDomain_dichotomy p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp h1
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp h2
    have hzw := mul_ne_one_of_fst_snd_coe hz.symm hw.symm
    have hp : p = coeProdOmega z w hzw :=
      omegaDomain_ext_fst_snd (by simpa using hz.symm) (by simpa using hw.symm)
    have hfix : inducedOmegaAut (ψ * psiTzw z w hzw) omegaOrigin = omegaOrigin := by
      rw [inducedOmegaAut_mul, Diffeomorph.mul_apply, ← omegaTzw_def, omegaTzw_omegaOrigin, ← hp]
      exact (inducedOmegaAut ψ).apply_symm_apply omegaOrigin
    obtain ⟨γ, hγ⟩ := (inducedOmegaAut_fix_origin_iff _).mp hfix
    refine ⟨z, w, hzw, γ, Or.inl ?_⟩
    rw [← hγ, inducedOmegaAut_mul, ← omegaTzw_def, mul_assoc, omegaTzw_mul_self, mul_one]
  · let z : ℂ := OnePoint.invChart p.fst; let w : ℂ := OnePoint.invChart p.snd
    have hzw : z * w ≠ 1 := invChart_fst_mul_snd_ne_one h1 h2
    have hp : p = (omegaFlip * omegaSwap) (coeProdOmega z w hzw) := omegaDomain_ext_fst_snd
      (by rw [Diffeomorph.mul_apply, fst_omegaFlip, snd_omegaSwap, fst_coeProdOmega,
        ← invOnePoint_eq_coe_invChart h1, invOnePoint_invOnePoint])
      (by rw [Diffeomorph.mul_apply, snd_omegaFlip, fst_omegaSwap, snd_coeProdOmega,
        ← invOnePoint_eq_coe_invChart h2, invOnePoint_invOnePoint])
    have hfix :
        inducedOmegaAut (ψ * invOnePointAut * psiTzw z w hzw) omegaOrigin = omegaOrigin := by
      rw [inducedOmegaAut_mul, inducedOmegaAut_mul, inducedOmegaAut_invOnePointAut,
        ← omegaTzw_def, Diffeomorph.mul_apply, Diffeomorph.mul_apply, omegaTzw_omegaOrigin, ← hp]
      exact (inducedOmegaAut ψ).apply_symm_apply omegaOrigin
    obtain ⟨γ, hγ⟩ := (inducedOmegaAut_fix_origin_iff _).mp hfix
    have hψ : ψ = (ψ * invOnePointAut * psiTzw z w hzw) * (psiTzw z w hzw * invOnePointAut) := by
      rw [mul_assoc (ψ * invOnePointAut), ← mul_assoc (psiTzw z w hzw), psiTzw_mul_self,
        one_mul, mul_assoc, invOnePointAut_mul_self, mul_one]
    refine ⟨z, w, hzw, γ, Or.inr ?_⟩
    conv_lhs => rw [hψ]
    rw [inducedOmegaAut_mul, hγ, inducedOmegaAut_mul, ← omegaTzw_def,
      inducedOmegaAut_invOnePointAut, ← mul_assoc, ← mul_assoc]

/-- Every element `inducedOmegaAut ψ * omegaSwap` lies in the second or third coset of
$\varrho_\gamma \circ T_{z, w}$. -/
theorem inducedOmegaAut_mul_omegaSwap_eq_normalForm (ψ : RiemannSphereAut) :
    ∃ (z w : ℂ) (hzw : z * w ≠ 1) (γ : ℂˣ),
      inducedOmegaAut ψ * omegaSwap = omegaRho γ * omegaTzw z w hzw * omegaSwap ∨
        inducedOmegaAut ψ * omegaSwap = omegaRho γ * omegaTzw z w hzw * omegaFlip := by
  obtain ⟨z, w, hzw, γ, h1 | h4⟩ := inducedOmegaAut_eq_normalForm ψ
  · exact ⟨z, w, hzw, γ, Or.inl (by rw [h1])⟩
  · exact ⟨z, w, hzw, γ, Or.inr (by
      rw [h4, mul_assoc _ omegaSwap omegaSwap, omegaSwap_mul_self, mul_one])⟩

/-- Four-coset normal form for the Möbius group $\mathcal{M}$ of $\Omega$. -/
theorem moebius_normalForm {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    ∃ (z w : ℂ) (hzw : z * w ≠ 1) (γ : ℂˣ),
      T = omegaRho γ * omegaTzw z w hzw ∨
        T = omegaRho γ * omegaTzw z w hzw * omegaSwap ∨
        T = omegaRho γ * omegaTzw z w hzw * omegaFlip ∨
        T = omegaRho γ * omegaTzw z w hzw * omegaFlip * omegaSwap := by
  rcases hT with ⟨ψ, rfl | rfl⟩
  · obtain ⟨z, w, hzw, γ, h | h⟩ := inducedOmegaAut_eq_normalForm ψ
    · exact ⟨z, w, hzw, γ, Or.inl h⟩
    · exact ⟨z, w, hzw, γ, Or.inr (Or.inr (Or.inr h))⟩
  · obtain ⟨z, w, hzw, γ, h | h⟩ := inducedOmegaAut_mul_omegaSwap_eq_normalForm ψ
    · exact ⟨z, w, hzw, γ, Or.inr (Or.inl h)⟩
    · exact ⟨z, w, hzw, γ, Or.inr (Or.inr (Or.inl h))⟩

/-- `omegaSwap` does not belong to the two-coset subset
$\{\varrho_\gamma \circ T_{z, w}\} \cup \{\varrho_\gamma \circ T_{z, w} \circ \mathcal{F}\}$. -/
theorem omegaSwap_not_in_twoCosetSet :
    ¬ ∃ (z w : ℂ) (hzw : z * w ≠ 1) (γ : ℂˣ),
      omegaSwap = omegaRho γ * omegaTzw z w hzw ∨
        omegaSwap = omegaRho γ * omegaTzw z w hzw * omegaFlip := by
  rintro ⟨z, w, hzw, γ, h | h⟩
  · exact inducedOmegaAut_ne_mul_omegaSwap (scaleOnePointAut γ * psiTzw z w hzw) 1 (by
      rw [inducedOmegaAut_mul, inducedOmegaAut_scaleOnePointAut, ← omegaTzw_def, ← h,
        inducedOmegaAut_one, one_mul])
  · have h0 := congrArg (fun T : OmegaAut ↦ (T omegaOrigin).fst) h
    simp only [omegaSwap_omegaOrigin, fst_omegaOrigin, Diffeomorph.mul_apply,
      omegaFlip_omegaOrigin, fst_omegaRho, fst_omegaTzw, fst_omegaInfty, psiTzw_infty] at h0
    by_cases hw : w = 0
    · subst hw; simp at h0
    · simp [hw, Units.ne_zero] at h0

/-- Explicit factorization of `omegaSwap` as a product of `omegaFlip`, `T_{1, 0}`, and
`T_{0, 1}`. -/
theorem omegaSwap_eq_flip_mul_tzw :
    omegaSwap =
      omegaFlip * omegaTzw 1 0 (by simp) * omegaTzw 0 1 (by simp) * omegaTzw 1 0 (by simp) := by
  have hmat :
      tzwGL 1 0 (by simp) * tzwGL 0 1 (by simp) * tzwGL 1 0 (by simp) = localInvOnePointGL := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tzwGL, localInvOnePointGL]
  have hpsi : psiTzw 1 0 (by simp) * psiTzw 0 1 (by simp) * psiTzw 1 0 (by simp) =
      invOnePointAut := by
    simp only [psiTzw, constSmul_mul, hmat, invOnePointAut_eq_constSmul]
  have hind : omegaTzw 1 0 (by simp) * omegaTzw 0 1 (by simp) * omegaTzw 1 0 (by simp) =
      omegaFlip * omegaSwap := by
    simp only [omegaTzw_def, ← inducedOmegaAut_mul, hpsi, inducedOmegaAut_invOnePointAut]
  rw [mul_assoc omegaFlip, mul_assoc omegaFlip, hind, ← mul_assoc, omegaFlip_mul_self, one_mul]

/-- The Möbius group $\mathcal{M}$ is generated as a subgroup of $\mathrm{Aut}(\Omega)$ by
$\mathcal{F}$, $\{T_{z, w} : z w \ne 1\}$, and $\{\varrho_\gamma : \gamma \in \mathbb{C}^*\}$. -/
theorem omegaMoebiusSubgroup_closure_generators :
    Subgroup.closure ({omegaFlip} ∪ {T : OmegaAut | ∃ (z w : ℂ) (hzw : z * w ≠ 1),
      T = omegaTzw z w hzw} ∪ Set.range omegaRho) = omegaMoebiusSubgroup := by
  let S : Set OmegaAut := {omegaFlip} ∪
    {T : OmegaAut | ∃ (z w : ℂ) (hzw : z * w ≠ 1), T = omegaTzw z w hzw} ∪ Set.range omegaRho
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) fun T hT ↦ ?_
  · rintro T ((rfl | ⟨z, w, hzw, rfl⟩) | ⟨γ, rfl⟩)
    · exact omegaFlip_mem_omegaMoebiusSubgroup
    · exact omegaTzw_mem_omegaMoebiusSubgroup z w hzw
    · exact omegaRho_mem_omegaMoebiusSubgroup γ
  · have hF : omegaFlip ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inl (Or.inl rfl))
    have hTzw : ∀ (z w : ℂ) (hzw : z * w ≠ 1), omegaTzw z w hzw ∈ Subgroup.closure S :=
      fun z w hzw ↦ Subgroup.subset_closure (Or.inl (Or.inr ⟨z, w, hzw, rfl⟩))
    have hRho : ∀ γ : ℂˣ, omegaRho γ ∈ Subgroup.closure S :=
      fun γ ↦ Subgroup.subset_closure (Or.inr ⟨γ, rfl⟩)
    have hSwap : omegaSwap ∈ Subgroup.closure S := by
      rw [omegaSwap_eq_flip_mul_tzw]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hF (hTzw 1 0 _))
        (hTzw 0 1 _)) (hTzw 1 0 _)
    obtain ⟨z, w, hzw, γ, rfl | rfl | rfl | rfl⟩ := moebius_normalForm hT
    · exact Subgroup.mul_mem _ (hRho γ) (hTzw z w hzw)
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hRho γ) (hTzw z w hzw)) hSwap
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hRho γ) (hTzw z w hzw)) hF
    · exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hRho γ) (hTzw z w hzw)) hF) hSwap

/-- For any `z : Complex.UnitDisc`, `(z : ℂ) * conj (z : ℂ) ≠ 1`. -/
theorem unitDisc_mul_conj_ne_one (z : Complex.UnitDisc) : (z : ℂ) * conj (z : ℂ) ≠ 1 :=
  mem_omegaSet_coe_coe_iff.mp (ellDisc z).mem_omegaSet

private lemma one_sub_conj_mul_ne_zero (z u : Complex.UnitDisc) :
    1 - conj (z : ℂ) * (u : ℂ) ≠ 0 := fun h ↦ by
  have h1 : ‖conj (z : ℂ) * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [z.norm_lt_one, u.norm_lt_one, norm_nonneg (z : ℂ), norm_nonneg (u : ℂ)]
  rw [show conj (z : ℂ) * (u : ℂ) = 1 by linear_combination -h, norm_one] at h1
  exact lt_irrefl 1 h1

private lemma norm_unitDiscSymmetry_lt_one (z u : Complex.UnitDisc) :
    ‖((z : ℂ) - (u : ℂ)) / (1 - conj (z : ℂ) * (u : ℂ))‖ < 1 := by
  have hz : Complex.normSq (z : ℂ) < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [z.norm_lt_one, norm_nonneg (z : ℂ)]
  have hu : Complex.normSq (u : ℂ) < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [u.norm_lt_one, norm_nonneg (u : ℂ)]
  have hdiff : Complex.normSq (1 - conj (z : ℂ) * (u : ℂ)) -
      Complex.normSq ((z : ℂ) - (u : ℂ)) =
      (1 - Complex.normSq (z : ℂ)) * (1 - Complex.normSq (u : ℂ)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (one_sub_conj_mul_ne_zero z u))]
  have hsq : ‖(z : ℂ) - (u : ℂ)‖ ^ 2 < ‖1 - conj (z : ℂ) * (u : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; nlinarith
  nlinarith [norm_nonneg ((z : ℂ) - (u : ℂ)), norm_nonneg (1 - conj (z : ℂ) * (u : ℂ))]

private lemma mobius_involutive_aux {z w u : ℂ} (h1 : 1 - w * u ≠ 0) (hzw : 1 - z * w ≠ 0) :
    (z - (z - u) / (1 - w * u)) / (1 - w * ((z - u) / (1 - w * u))) = u := by
  have hnum : z - (z - u) / (1 - w * u) = u * (1 - z * w) / (1 - w * u) := by
    rw [eq_div_iff h1]; calc (z - (z - u) / (1 - w * u)) * (1 - w * u)
        = z * (1 - w * u) - (z - u) / (1 - w * u) * (1 - w * u) := by ring
      _ = u * (1 - z * w) := by rw [div_mul_cancel₀ _ h1]; ring
  have hden : 1 - w * ((z - u) / (1 - w * u)) = (1 - z * w) / (1 - w * u) := by
    rw [eq_div_iff h1]; calc (1 - w * ((z - u) / (1 - w * u))) * (1 - w * u)
        = (1 - w * u) - w * ((z - u) / (1 - w * u) * (1 - w * u)) := by ring
      _ = 1 - z * w := by rw [div_mul_cancel₀ _ h1]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ hzw]

private def unitDiscSymmetryFun (z u : Complex.UnitDisc) : Complex.UnitDisc :=
  ⟨((z : ℂ) - (u : ℂ)) / (1 - conj (z : ℂ) * (u : ℂ)),
    by simpa using norm_unitDiscSymmetry_lt_one z u⟩

private lemma unitDiscSymmetryFun_involutive (z : Complex.UnitDisc) :
    Function.Involutive (unitDiscSymmetryFun z) := fun u ↦
  Subtype.ext (mobius_involutive_aux (one_sub_conj_mul_ne_zero z u)
    (sub_ne_zero.mpr (unitDisc_mul_conj_ne_one z).symm))

/-- Self-inverse holomorphic disk symmetry $u \mapsto (z - u) / (1 - \overline{z} u)$ on
`Complex.UnitDisc` inducing $T_{z, \overline{z}}$. -/
def unitDiscSymmetry (z : Complex.UnitDisc) : Complex.UnitDisc ≃ Complex.UnitDisc where
  toFun := unitDiscSymmetryFun z; invFun := unitDiscSymmetryFun z
  left_inv := unitDiscSymmetryFun_involutive z; right_inv := unitDiscSymmetryFun_involutive z

@[simp] theorem coe_unitDiscSymmetry (z u : Complex.UnitDisc) :
    (unitDiscSymmetry z u : ℂ) = ((z : ℂ) - (u : ℂ)) / (1 - conj (z : ℂ) * (u : ℂ)) := by
  rw [unitDiscSymmetry]; rfl
theorem unitDiscSymmetry_involutive (z : Complex.UnitDisc) :
    Function.Involutive (unitDiscSymmetry z) := (unitDiscSymmetry z).left_inv
theorem unitDiscSymmetry_ne_refl (z : Complex.UnitDisc) :
    unitDiscSymmetry z ≠ Equiv.refl Complex.UnitDisc := by
  intro h
  by_cases hz : (z : ℂ) = 0
  · let u0 : Complex.UnitDisc := ⟨(1 / 2 : ℂ), by simp; norm_num⟩
    have hu := congrArg (fun f : Complex.UnitDisc ≃ Complex.UnitDisc ↦ (f u0 : ℂ)) h
    rw [coe_unitDiscSymmetry, hz] at hu
    simp only [zero_sub, map_zero, zero_mul, sub_zero, div_one] at hu
    change -(1 / 2 : ℂ) = (1 / 2 : ℂ) at hu; norm_num at hu
  · have h0 := congrArg (fun f : Complex.UnitDisc ≃ Complex.UnitDisc ↦ (f 0 : ℂ)) h
    simpa using hz (by simpa using h0)
theorem psiTzw_conj_unitDisc (z u : Complex.UnitDisc) :
    psiTzw (z : ℂ) (conj (z : ℂ)) (unitDisc_mul_conj_ne_one z) ((u : ℂ) : OnePoint ℂ) =
      (((unitDiscSymmetry z u : ℂ)) : OnePoint ℂ) := by
  rw [psiTzw_coe_of_ne _ _ _ (one_sub_conj_mul_ne_zero z u), coe_unitDiscSymmetry]

/-- $T_{z, \overline{z}}$ restricts on the half-diagonal $\mathrm{L}_{\mathbb{D}}$ to the
self-inverse disk automorphism `unitDiscSymmetry z`. -/
theorem omegaTzw_conj_ellDisc (z u : Complex.UnitDisc) :
    omegaTzw (z : ℂ) (conj (z : ℂ)) (unitDisc_mul_conj_ne_one z) (ellDisc u) =
      ellDisc (unitDiscSymmetry z u) := by
  have h2 : 1 - (z : ℂ) * conj (u : ℂ) ≠ 0 := fun h0 ↦
    one_sub_conj_mul_ne_zero z u (by simpa using congrArg (conj : ℂ →+* ℂ) h0)
  refine omegaDomain_ext_fst_snd
    (by rw [fst_omegaTzw, fst_ellDisc, psiTzw_conj_unitDisc, fst_ellDisc]) ?_
  rw [snd_omegaTzw, snd_ellDisc, psiTzw_coe_of_ne _ _ _ h2, snd_ellDisc, coe_unitDiscSymmetry]
  congr 1; simp [map_div₀]

/-- For every `z : ℂ`, `z * (-conj z) ≠ 1`. -/
theorem mul_neg_conj_ne_one (z : ℂ) : z * (-conj z) ≠ 1 := by
  intro h; have hre := congrArg Complex.re h
  rw [mul_neg, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
  linarith [Complex.normSq_nonneg z]
theorem psiTzw_neg_conj_mul_self (z : ℂ) :
    psiTzw z (-conj z) (mul_neg_conj_ne_one z) *
      psiTzw z (-conj z) (mul_neg_conj_ne_one z) = 1 :=
  psiTzw_mul_self z (-conj z) (mul_neg_conj_ne_one z)
theorem psiTzw_neg_conj_ne_one (z : ℂ) :
    psiTzw z (-conj z) (mul_neg_conj_ne_one z) ≠ 1 := by
  intro h
  by_cases hz : z = 0
  · subst hz
    have h1 := congrArg (fun f : RiemannSphereAut ↦ f ((1 : ℂ) : OnePoint ℂ)) h
    rw [psiTzw_coe_of_ne 0 (-conj 0) _ (by simp), Diffeomorph.one_apply] at h1
    simp at h1; norm_num at h1
  · have h0 := congrArg (fun f : RiemannSphereAut ↦ f ((0 : ℂ) : OnePoint ℂ)) h
    simpa using hz (OnePoint.coe_eq_coe.mp (by simpa using h0))

/-- $T_{z, -\overline{z}}$ preserves the rotated diagonal $\mathrm{L}_{\widehat{\mathbb{C}}}$ via
$\psi_{z, -\overline{z}}$. -/
theorem omegaTzw_neg_conj_ellHatC (z : ℂ) (x : OnePoint ℂ) :
    omegaTzw z (-conj z) (mul_neg_conj_ne_one z) (ellHatC x) =
      ellHatC (psiTzw z (-conj z) (mul_neg_conj_ne_one z) x) := by
  refine omegaDomain_ext_fst_snd (by simp) ?_
  rw [snd_omegaTzw, snd_ellHatC, snd_ellHatC]
  induction x using OnePoint.rec with
  | infty => by_cases hz : z = 0 <;> simp [psiTzw_infty, hz]
  | coe u =>
    by_cases hu : 1 - (-conj z) * u = 0
    · have hu' : 1 - z * (-conj u) = 0 := by
        simpa [mul_comm] using congrArg (conj : ℂ →+* ℂ) hu
      rw [negConjOnePoint_coe, psiTzw_coe_of_eq _ _ _ hu', psiTzw_coe_of_eq _ _ _ hu,
        negConjOnePoint_infty]
    · have hu' : 1 - z * (-conj u) ≠ 0 := fun h0 ↦
        hu (by simpa [mul_comm] using congrArg (conj : ℂ →+* ℂ) h0)
      rw [negConjOnePoint_coe, psiTzw_coe_of_ne _ _ _ hu', psiTzw_coe_of_ne _ _ _ hu,
        negConjOnePoint_coe]
      congr 1; simp only [map_div₀, map_sub, map_one, map_mul, map_neg, Complex.conj_conj]; ring

/-- $\psi_{z, -\overline{z}}$ commutes with the antipodal map on $\widehat{\mathbb{C}}$. -/
theorem psiTzw_neg_conj_antipode (z : ℂ) (x : OnePoint ℂ) :
    psiTzw z (-conj z) (mul_neg_conj_ne_one z) (OnePoint.antipode x) =
      OnePoint.antipode (psiTzw z (-conj z) (mul_neg_conj_ne_one z) x) := by
  have h := congrArg (fun p : OmegaDomain ↦ invOnePoint p.snd) (omegaTzw_neg_conj_ellHatC z x)
  simpa [omegaTzw_def, snd_inducedOmegaAut, snd_ellHatC, invOnePoint_negConjOnePoint,
    invOnePoint_invOnePoint] using h

/-- $\psi_{z, -\overline{z}}$ is a rigid motion of $\widehat{\mathbb{C}}$ represented by a matrix
in $\mathrm{SU}(2)$. -/
theorem psiTzw_neg_conj_mem_specialUnitary (z : ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∀ x : OnePoint ℂ,
        psiTzw z (-conj z) (mul_neg_conj_ne_one z) x =
          Matrix.specialUnitaryGroup.toPSL U • x := by
  have hr_pos : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hsqrt_ne : (Real.sqrt (1 + Complex.normSq z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr_pos)
  let c : ℂ := Complex.I / (Real.sqrt (1 + Complex.normSq z) : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := c • Matrix.of ![![(-1 : ℂ), z], ![conj z, 1]]
  have hdet : M.det = 1 := by
    have hsq : (Real.sqrt (1 + Complex.normSq z) : ℂ) ^ 2 = (1 : ℂ) + (Complex.normSq z : ℂ) := by
      norm_cast; exact Real.sq_sqrt hr_pos.le
    simp only [M, det_smul, Fintype.card_fin, det_fin_two_of, c]
    rw [div_pow, Complex.I_sq, hsq, show (-1 : ℂ) * 1 - z * conj z =
      -((1 : ℂ) + (Complex.normSq z : ℂ)) by rw [Complex.mul_conj]; ring]
    field_simp [show (1 : ℂ) + (Complex.normSq z : ℂ) ≠ 0 by exact_mod_cast hr_pos.ne']
  let S : SL(2, ℂ) := ⟨M, hdet⟩
  have hg_smul : ∀ x : OnePoint ℂ,
      (S : PSL(2, ℂ)) • x = psiTzw z (-conj z) (mul_neg_conj_ne_one z) x := by
    intro x
    have hgl : (S : GL (Fin 2) ℂ) = GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 c (div_ne_zero Complex.I_ne_zero hsqrt_ne)) *
        tzwGL z (-conj z) (mul_neg_conj_ne_one z) := by
      apply Units.ext; change (M : Matrix (Fin 2) (Fin 2) ℂ) = _
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, c, tzwGL]
    rw [OnePoint.pslMk_smul, hgl, mul_smul, TauCeti.scalar_smul_onePoint_eq_self, psiTzw_eq_smul]
  obtain ⟨U, hU⟩ : (S : PSL(2, ℂ)) ∈ (Matrix.specialUnitaryGroup.toPSL :
      Matrix.specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
    rw [Matrix.ProjectiveSpecialLinearGroup.mem_range_toPSL_iff_forall_smul_antipode]
    intro x; rw [hg_smul, hg_smul, psiTzw_neg_conj_antipode]
  exact ⟨U, fun x ↦ by rw [hU, hg_smul]⟩

/-! ### 3. Characterization of point-swapping involutions and composition laws -/

/-- Characterization of $T \in \mathcal{M}$ interchanging $(\infty, \infty)$ and $(0, 0)$
(`\label{lem:TzwProperties}`(e)). -/
theorem moebius_swap_origin_infty_iff {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    (T omegaInfty = omegaOrigin ∧ T omegaOrigin = omegaInfty) ↔
      ∃ γ : ℂˣ, T = omegaRho γ * omegaFlip ∨ T = omegaRho γ * omegaFlip * omegaSwap := by
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ by rcases hγ with rfl | rfl <;> simp⟩
  have hfix : (T * omegaFlip) omegaOrigin = omegaOrigin := by
    have h1 : (omegaFlip * T) omegaOrigin = omegaOrigin := by
      rw [Diffeomorph.mul_apply, h0, omegaFlip_omegaInfty]
    rwa [omegaFlip_mul_comm_of_mem_moebius hT] at h1
  obtain ⟨γ, hγ | hγ⟩ := (moebius_fix_origin_iff
    (omegaMoebiusSubgroup.mul_mem hT omegaFlip_mem_omegaMoebiusSubgroup)).mp hfix
  · exact ⟨γ, Or.inl (by rw [← hγ, mul_assoc, omegaFlip_mul_self, mul_one])⟩
  · refine ⟨γ, Or.inr ?_⟩
    calc T = (T * omegaFlip) * omegaFlip := by rw [mul_assoc, omegaFlip_mul_self, mul_one]
      _ = omegaRho γ * (omegaSwap * omegaFlip) := by rw [hγ, mul_assoc]
      _ = omegaRho γ * omegaFlip * omegaSwap := by rw [omegaSwap_mul_omegaFlip, mul_assoc]

private lemma omegaRho_swap_tzw_eq_tzwTilde {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : z * w ≠ 1) :
    omegaRho (Units.mk0 (z / w) (div_ne_zero hz hw)) * omegaSwap * omegaTzw z w hzw =
      omegaTzwTilde (z : OnePoint ℂ) (w : OnePoint ℂ) (by simp [hz]) (by simp [hw])
        (mem_omegaSet_coe_coe_iff.mpr hzw) := by
  let γ : ℂˣ := Units.mk0 (z / w) (div_ne_zero hz hw)
  let c : ℂˣ := Units.mk0 (-z) (neg_ne_zero.mpr hz)
  have hwz_inv : w⁻¹ * z⁻¹ ≠ 1 := by
    simpa [OnePoint.invChart_coe] using
      invChart_snd_mul_fst_ne_one (z := (z : OnePoint ℂ)) (w := (w : OnePoint ℂ))
        (by simp [hz]) (by simp [hw]) (mem_omegaSet_coe_coe_iff.mpr hzw)
  have hmat : scaleGL γ * tzwGL w z (by rwa [mul_comm]) =
      GeneralLinearGroup.scalar (Fin 2) c * (tzwGL w⁻¹ z⁻¹ hwz_inv * localInvOnePointGL) := by
    have h00 : -(z / w) = (-z) * w⁻¹ := by rw [div_eq_mul_inv, neg_mul]
    have h01 : (z / w) * w = z := div_mul_cancel₀ z hw
    have h11 : (1 : ℂ) = (-z) * (-z⁻¹) := by rw [neg_mul_neg, mul_inv_cancel₀ hz]
    ext i j; fin_cases i <;> fin_cases j
    · simpa [γ, c, scaleGL, tzwGL, localInvOnePointGL] using h00
    · simpa [γ, c, scaleGL, tzwGL, localInvOnePointGL] using h01
    · simp [γ, c, scaleGL, tzwGL, localInvOnePointGL]
    · simpa [γ, c, scaleGL, tzwGL, localInvOnePointGL] using h11
  have hpsi : scaleOnePointAut γ * psiTzw w z (by rwa [mul_comm]) =
      psiTzw w⁻¹ z⁻¹ hwz_inv * invOnePointAut := by
    simp only [scaleOnePointAut, psiTzw, invOnePointAut_eq_constSmul, constSmul_mul]
    exact sphereAut_eq_of_gl _ _ c hmat
  have hsw : omegaSwap * omegaTzw z w hzw = omegaTzw w z (by rwa [mul_comm]) * omegaSwap := by
    rw [← omegaSwap_mul_omegaTzw_mul_omegaSwap z w hzw, mul_assoc, omegaSwap_mul_self, mul_one]
  rw [omegaTzwTilde_def, mul_assoc (omegaRho γ), hsw, ← mul_assoc (omegaRho γ),
    ← inducedOmegaAut_scaleOnePointAut, omegaTzw_def, ← inducedOmegaAut_mul, hpsi,
    inducedOmegaAut_mul, ← omegaTzw_def, inducedOmegaAut_invOnePointAut, ← mul_assoc,
    mul_assoc _ omegaSwap, omegaSwap_mul_self, mul_one]
  simp only [OnePoint.invChart_coe]

private lemma moebius_swap_origin_coe_aux {z w : ℂ} (hzw : z * w ≠ 1) {T : OmegaAut}
    (hT : T ∈ omegaMoebiusSubgroup) (ht1 : T (coeProdOmega z w hzw) = omegaOrigin) :
    ∃ γ : ℂˣ, T = omegaRho γ * omegaTzw z w hzw ∨
      T = omegaRho γ * omegaSwap * omegaTzw z w hzw := by
  have hfix : (T * omegaTzw z w hzw) omegaOrigin = omegaOrigin := by
    rw [Diffeomorph.mul_apply, omegaTzw_omegaOrigin, ht1]
  obtain ⟨γ, hγ | hγ⟩ := (moebius_fix_origin_iff
    (omegaMoebiusSubgroup.mul_mem hT (omegaTzw_mem_omegaMoebiusSubgroup z w hzw))).mp hfix
  · exact ⟨γ, Or.inl (by rw [← hγ, mul_assoc, omegaTzw_mul_self, mul_one])⟩
  · exact ⟨γ, Or.inr (by rw [← hγ, mul_assoc, omegaTzw_mul_self, mul_one])⟩

private lemma moebius_swap_origin_coe_cases {z w : ℂ} (hzw : z * w ≠ 1) {T : OmegaAut}
    (hT : T ∈ omegaMoebiusSubgroup) (ht1 : T (coeProdOmega z w hzw) = omegaOrigin)
    (ht0 : T omegaOrigin = coeProdOmega z w hzw) :
    (∃ γ : ℂˣ, T = omegaRho γ * omegaTzw z w hzw ∧ (γ : ℂ) * z = z ∧
      ((γ⁻¹ : ℂˣ) : ℂ) * w = w) ∨
    (∃ γ : ℂˣ, T = omegaRho γ * omegaSwap * omegaTzw z w hzw ∧ (γ : ℂ) * w = z ∧
      ((γ⁻¹ : ℂˣ) : ℂ) * z = w) := by
  obtain ⟨γ, hTeq | hTeq⟩ := moebius_swap_origin_coe_aux hzw hT ht1
  · have h0 := ht0.symm.trans (by rw [hTeq, Diffeomorph.mul_apply, omegaTzw_omegaOrigin])
    have h1 := congrArg OmegaDomain.fst h0; have h2 := congrArg OmegaDomain.snd h0
    simp only [fst_coeProdOmega, snd_coeProdOmega, fst_omegaRho, snd_omegaRho,
      scaleOnePoint_coe, OnePoint.coe_eq_coe] at h1 h2
    exact Or.inl ⟨γ, hTeq, h1.symm, h2.symm⟩
  · have h0 := ht0.symm.trans (by
      rw [hTeq, Diffeomorph.mul_apply, Diffeomorph.mul_apply, omegaTzw_omegaOrigin])
    have h1 := congrArg OmegaDomain.fst h0; have h2 := congrArg OmegaDomain.snd h0
    simp only [fst_coeProdOmega, snd_coeProdOmega, fst_omegaRho, snd_omegaRho,
      fst_omegaSwap, snd_omegaSwap, scaleOnePoint_coe, OnePoint.coe_eq_coe] at h1 h2
    exact Or.inr ⟨γ, hTeq, h1.symm, h2.symm⟩

private lemma units_eq_one_of_mul_eq {γ : ℂˣ} {a : ℂ} (ha : a ≠ 0) (h : (γ : ℂ) * a = a) :
    γ = 1 :=
  Units.ext (mul_right_cancel₀ ha (by simpa using h))

/-- Characterization of $T \in \mathcal{M}$ interchanging $(z, w) \in \mathbb{C}^* \times
\mathbb{C}^*$ with $(0, 0)$ (`\label{lem:TzwProperties}`(a)). -/
theorem moebius_swap_origin_coe_nonzero_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : z * w ≠ 1) {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    (T (coeProdOmega z w hzw) = omegaOrigin ∧ T omegaOrigin = coeProdOmega z w hzw) ↔
      T = omegaTzw z w hzw ∨
        T = omegaTzwTilde (z : OnePoint ℂ) (w : OnePoint ℂ) (by simp [hz]) (by simp [hw])
          (mem_omegaSet_coe_coe_iff.mpr hzw) := by
  refine ⟨fun ⟨ht1, ht0⟩ ↦ ?_, ?_⟩
  · rcases moebius_swap_origin_coe_cases hzw hT ht1 ht0 with ⟨γ, hTeq, h1, _⟩ | ⟨γ, hTeq, h1, _⟩
    · exact Or.inl (by rw [hTeq, units_eq_one_of_mul_eq hz h1, omegaRho_one, one_mul])
    · exact Or.inr (by
        rw [hTeq, show γ = Units.mk0 (z / w) (div_ne_zero hz hw) from
          Units.ext ((eq_div_iff hw).mpr h1), omegaRho_swap_tzw_eq_tzwTilde hz hw hzw])
  · rintro (rfl | rfl)
    · exact ⟨omegaTzw_self z w hzw, omegaTzw_omegaOrigin z w hzw⟩
    · exact ⟨omegaTzwTilde_self _ _ _ _ _, omegaTzwTilde_omegaOrigin _ _ _ _ _⟩

/-- Characterization of $T \in \mathcal{M}$ interchanging $(z, w) \in \mathbb{C} \times \mathbb{C}$
on a single coordinate axis (`z = 0 ∧ w ≠ 0` or `z ≠ 0 ∧ w = 0`) with `(0, 0)`
(`\label{lem:TzwProperties}`(b)). -/
theorem moebius_swap_origin_coe_axis_iff {z w : ℂ} (hzw : z * w ≠ 1)
    (haxis : (z = 0 ∧ w ≠ 0) ∨ (z ≠ 0 ∧ w = 0)) {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    (T (coeProdOmega z w hzw) = omegaOrigin ∧ T omegaOrigin = coeProdOmega z w hzw) ↔
      T = omegaTzw z w hzw := by
  refine ⟨fun ⟨ht1, ht0⟩ ↦ ?_, fun h ↦ h ▸ ⟨omegaTzw_self z w hzw, omegaTzw_omegaOrigin z w hzw⟩⟩
  rcases moebius_swap_origin_coe_cases hzw hT ht1 ht0 with ⟨γ, hTeq, h1, h2⟩ | ⟨γ, hTeq, h1, h2⟩
  · rcases haxis with ⟨rfl, hw⟩ | ⟨hz, rfl⟩
    · have h' : (γ⁻¹ : ℂˣ) = 1 := units_eq_one_of_mul_eq hw h2
      rw [hTeq, inv_eq_one.mp h', omegaRho_one, one_mul]
    · rw [hTeq, units_eq_one_of_mul_eq hz h1, omegaRho_one, one_mul]
  · rcases haxis with ⟨rfl, hw⟩ | ⟨hz, rfl⟩
    · exact False.elim (hw (by simpa [Units.ne_zero] using h2.symm))
    · exact False.elim (hz (by simpa [Units.ne_zero] using h1.symm))

/-- Characterization of $T \in \mathcal{M}$ interchanging $(z, w) \in \widehat{\mathbb{C}}^* \times
\widehat{\mathbb{C}}^*$ having exactly one infinite coordinate with $(0, 0)$
(`\label{lem:TzwProperties}`(c)). -/
theorem moebius_swap_origin_infty_axis_iff {z w : OnePoint ℂ} (hz : z ≠ ((0 : ℂ) : OnePoint ℂ))
    (hw : w ≠ ((0 : ℂ) : OnePoint ℂ)) (hzw : (z, w) ∈ omegaSet)
    (hinf : (z = (∞ : OnePoint ℂ) ∧ w ≠ (∞ : OnePoint ℂ)) ∨
      (z ≠ (∞ : OnePoint ℂ) ∧ w = (∞ : OnePoint ℂ)))
    {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup) :
    (T (OmegaDomain.mk (z, w) hzw) = omegaOrigin ∧
        T omegaOrigin = OmegaDomain.mk (z, w) hzw) ↔
      T = omegaTzwTilde z w hz hw hzw := by
  let a : ℂ := OnePoint.invChart w; let b : ℂ := OnePoint.invChart z
  have hab : a * b ≠ 1 := invChart_snd_mul_fst_ne_one hz hw hzw
  have hinv0 : ∀ {x : OnePoint ℂ}, x ≠ ((0 : ℂ) : OnePoint ℂ) →
      (OnePoint.invChart x = 0 ↔ x = (∞ : OnePoint ℂ)) := fun {x} hx ↦
    ⟨fun h0 ↦ by have hi := congrArg OnePoint.invChart.symm h0
                 rwa [OnePoint.invChart.left_inv (by simpa using hx),
                   OnePoint.invChart_symm_zero] at hi, fun h ↦ by simp [h]⟩
  have haxis : (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
    rcases hinf with ⟨rfl, hwn⟩ | ⟨hzn, rfl⟩
    · exact Or.inr ⟨mt (hinv0 hw).mp hwn, by simp [b]⟩
    · exact Or.inl ⟨by simp [a], mt (hinv0 hz).mp hzn⟩
  have hflip_mk := omegaFlip_mk_eq_coeProd hz hw hzw
  have hmk_flip : omegaFlip (coeProdOmega a b hab) = OmegaDomain.mk (z, w) hzw := by
    rw [← hflip_mk, omegaFlip_omegaFlip]
  have hiff : (T (OmegaDomain.mk (z, w) hzw) = omegaOrigin ∧
      T omegaOrigin = OmegaDomain.mk (z, w) hzw) ↔
      ((T * omegaFlip) (coeProdOmega a b hab) = omegaOrigin ∧
        (T * omegaFlip) omegaOrigin = coeProdOmega a b hab) := by
    rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, hmk_flip, omegaFlip_omegaOrigin]
    have hcomm := congrArg (fun f : OmegaAut ↦ f omegaOrigin)
      (omegaFlip_mul_comm_of_mem_moebius hT)
    simp only [Diffeomorph.mul_apply, omegaFlip_omegaOrigin] at hcomm
    refine ⟨fun ⟨h1, h0⟩ ↦ ⟨h1, by rw [← hcomm, h0, hflip_mk]⟩, fun ⟨h1, h0⟩ ↦ ⟨h1, ?_⟩⟩
    have h'' := congrArg omegaFlip (hcomm.trans h0); rwa [omegaFlip_omegaFlip, hmk_flip] at h''
  rw [hiff, moebius_swap_origin_coe_axis_iff hab haxis
    (omegaMoebiusSubgroup.mul_mem hT omegaFlip_mem_omegaMoebiusSubgroup), omegaTzwTilde_def]
  exact ⟨fun h ↦ by rw [← h, mul_assoc, omegaFlip_mul_self, mul_one],
    fun h ↦ by rw [h, mul_assoc, omegaFlip_mul_self, mul_one]⟩

/-- Commutation of $T_{u, v}$ with scaling $\varrho_\gamma$. -/
theorem omegaTzw_comp_omegaRho (γ : ℂˣ) (u v : ℂ) (huv : u * v ≠ 1)
    (hγuv : ((γ : ℂ) * u) * (((γ⁻¹ : ℂˣ) : ℂ) * v) ≠ 1) :
    omegaTzw ((γ : ℂ) * u) (((γ⁻¹ : ℂˣ) : ℂ) * v) hγuv * omegaRho γ =
      omegaRho γ * omegaTzw u v huv := by
  have hmat : scaleGL γ * tzwGL u v huv =
      tzwGL ((γ : ℂ) * u) (((γ⁻¹ : ℂˣ) : ℂ) * v) hγuv * scaleGL γ := by
    have h10 : -(((γ⁻¹ : ℂˣ) : ℂ) * v) * (γ : ℂ) = -v := by
      rw [neg_mul, mul_right_comm, Units.inv_mul, one_mul]
    ext i j; fin_cases i <;> fin_cases j
    · simp [scaleGL, tzwGL]
    · simp [scaleGL, tzwGL]
    · simpa [scaleGL, tzwGL] using h10.symm
    · simp [scaleGL, tzwGL]
  have h1 : scaleOnePointAut γ * psiTzw u v huv =
      psiTzw ((γ : ℂ) * u) (((γ⁻¹ : ℂˣ) : ℂ) * v) hγuv * scaleOnePointAut γ := by
    simp only [scaleOnePointAut, psiTzw, constSmul_mul, hmat]
  rw [omegaTzw_def, omegaTzw_def, ← inducedOmegaAut_scaleOnePointAut, ← inducedOmegaAut_mul,
    ← inducedOmegaAut_mul, h1]

/-- Composition law for $T_{\alpha, \beta}$:
$T_{T_{\alpha, \beta}(u, v)} \circ T_{\alpha, \beta} =
\varrho_{\frac{\alpha v - 1}{1 - \beta u}} \circ T_{u, v}$. -/
theorem omegaTzw_comp_omegaTzw (α β u v : ℂ) (hαβ : α * β ≠ 1) (huv : u * v ≠ 1)
    (hu : 1 - β * u ≠ 0) (hv : 1 - α * v ≠ 0)
    (htuv : ((α - u) / (1 - β * u)) * ((β - v) / (1 - α * v)) ≠ 1) :
    omegaTzw ((α - u) / (1 - β * u)) ((β - v) / (1 - α * v)) htuv * omegaTzw α β hαβ =
      omegaRho (Units.mk0 ((α * v - 1) / (1 - β * u))
        (div_ne_zero (fun h ↦ hv (by linear_combination -h)) hu)) * omegaTzw u v huv := by
  let γ : ℂˣ := Units.mk0 ((α * v - 1) / (1 - β * u))
    (div_ne_zero (fun h ↦ hv (by linear_combination -h)) hu)
  let c : ℂˣ := Units.mk0 ((1 - α * β) / (1 - α * v)) (div_ne_zero (sub_ne_zero.mpr hαβ.symm) hv)
  have hu' : 1 - u * β ≠ 0 := fun h ↦ hu (by linear_combination h)
  have hv' : 1 - v * α ≠ 0 := fun h ↦ hv (by linear_combination h)
  have hmat : tzwGL ((α - u) / (1 - β * u)) ((β - v) / (1 - α * v)) htuv * tzwGL α β hαβ =
      GeneralLinearGroup.scalar (Fin 2) c * (scaleGL γ * tzwGL u v huv) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ, c, scaleGL, tzwGL] <;>
      field_simp [hu', hv'] <;> ring
  have hpsi : psiTzw ((α - u) / (1 - β * u)) ((β - v) / (1 - α * v)) htuv * psiTzw α β hαβ =
      scaleOnePointAut γ * psiTzw u v huv := by
    simp only [psiTzw, scaleOnePointAut, constSmul_mul]
    exact sphereAut_eq_of_gl _ _ c hmat
  rw [omegaTzw_def, omegaTzw_def, ← inducedOmegaAut_mul, hpsi, inducedOmegaAut_mul,
    inducedOmegaAut_scaleOnePointAut, ← omegaTzw_def]

private lemma moebius_invariance_aux {T A B : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    (hA : A ∈ omegaMoebiusSubgroup) (hB : B ∈ omegaMoebiusSubgroup)
    (hB_inv : B * B = 1) (hfix : (A * T * B) omegaOrigin = omegaOrigin) :
    ∃ (γ : ℂˣ) (τ : Bool), A * T = omegaRho γ * (if τ then omegaSwap else 1) * B := by
  obtain ⟨γ, hγ | hγ⟩ := (moebius_fix_origin_iff
    (omegaMoebiusSubgroup.mul_mem (omegaMoebiusSubgroup.mul_mem hA hT) hB)).mp hfix
  · exact ⟨γ, false, by simp [← hγ, mul_assoc, hB_inv]⟩
  · exact ⟨γ, true, by simp [← hγ, mul_assoc, hB_inv]⟩

/-- General invariance law (`\label{lem:invarianceonOmega}`(a)): if `T ∈ omegaMoebiusSubgroup`
maps `u` to `u'` (both in the affine chart), then `T_{u'} ∘ T = ϱ_γ ∘ S^τ ∘ T_u`. -/
theorem moebius_invariance_tzw {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    {u v u' v' : ℂ} (huv : u * v ≠ 1) (hu'v' : u' * v' ≠ 1)
    (hTu : T (coeProdOmega u v huv) = coeProdOmega u' v' hu'v') :
    ∃ (γ : ℂˣ) (τ : Bool),
      omegaTzw u' v' hu'v' * T = omegaRho γ * (if τ then omegaSwap else 1) * omegaTzw u v huv :=
  moebius_invariance_aux hT (omegaTzw_mem_omegaMoebiusSubgroup _ _ _)
    (omegaTzw_mem_omegaMoebiusSubgroup _ _ _) (omegaTzw_mul_self _ _ _)
    (by rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, omegaTzw_omegaOrigin, hTu, omegaTzw_self])

/-- General invariance law (`\label{lem:invarianceonOmega}`(b)): if `T ∈ omegaMoebiusSubgroup`
maps `(u, v)` to `(u', v')` (both in $\widehat{\mathbb{C}}^* \times \widehat{\mathbb{C}}^*$), then
$\widetilde{T}_{u', v'} \circ T = \varrho_\gamma \circ \mathcal{S}^\tau \circ
\widetilde{T}_{u, v}$. -/
theorem moebius_invariance_tzwTilde {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    {u v u' v' : OnePoint ℂ}
    (hu : u ≠ ((0 : ℂ) : OnePoint ℂ)) (hv : v ≠ ((0 : ℂ) : OnePoint ℂ)) (huv : (u, v) ∈ omegaSet)
    (hu' : u' ≠ ((0 : ℂ) : OnePoint ℂ)) (hv' : v' ≠ ((0 : ℂ) : OnePoint ℂ))
    (hu'v' : (u', v') ∈ omegaSet)
    (hTu : T (OmegaDomain.mk (u, v) huv) = OmegaDomain.mk (u', v') hu'v') :
    ∃ (γ : ℂˣ) (τ : Bool),
      omegaTzwTilde u' v' hu' hv' hu'v' * T =
        omegaRho γ * (if τ then omegaSwap else 1) * omegaTzwTilde u v hu hv huv :=
  moebius_invariance_aux hT (omegaTzwTilde_mem_omegaMoebiusSubgroup _ _ _ _ _)
    (omegaTzwTilde_mem_omegaMoebiusSubgroup _ _ _ _ _) (omegaTzwTilde_mul_self _ _ _ _ _)
    (by rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, omegaTzwTilde_omegaOrigin, hTu,
      omegaTzwTilde_self])

/-- Mixed invariance law (`\label{lem:invarianceonOmega}`(c)): if `T ∈ omegaMoebiusSubgroup`
maps affine `(u, v)` to punctured-sphere `(u', v')`, then
$\widetilde{T}_{u', v'} \circ T = \varrho_\gamma \circ \mathcal{S}^\tau \circ T_{u, v}$. -/
theorem moebius_invariance_tzw_tzwTilde {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    {u v : ℂ} (huv : u * v ≠ 1) {u' v' : OnePoint ℂ}
    (hu' : u' ≠ ((0 : ℂ) : OnePoint ℂ)) (hv' : v' ≠ ((0 : ℂ) : OnePoint ℂ))
    (hu'v' : (u', v') ∈ omegaSet)
    (hTu : T (coeProdOmega u v huv) = OmegaDomain.mk (u', v') hu'v') :
    ∃ (γ : ℂˣ) (τ : Bool),
      omegaTzwTilde u' v' hu' hv' hu'v' * T =
        omegaRho γ * (if τ then omegaSwap else 1) * omegaTzw u v huv :=
  moebius_invariance_aux hT (omegaTzwTilde_mem_omegaMoebiusSubgroup _ _ _ _ _)
    (omegaTzw_mem_omegaMoebiusSubgroup _ _ _) (omegaTzw_mul_self _ _ _)
    (by rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, omegaTzw_omegaOrigin, hTu,
      omegaTzwTilde_self])


end

end Papers.arxiv_2312_12931

end
