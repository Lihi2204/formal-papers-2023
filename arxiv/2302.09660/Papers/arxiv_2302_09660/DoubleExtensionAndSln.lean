module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2302_09660.GeneralTheory
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Double Extensions, Oscillator Groups and Algebras, and $\mathfrak{sl}(n, \mathbb{R})$

This module formalizes the remaining theorems of Section 2 of Ait Brik and Boucetta
(`arXiv:2302.09660v1`):

1. **Product of quadratic Lie algebras and non-existence of $k$-symplectic structures on
   $\delta_A(\mathfrak{g}) \oplus \mathfrak{h}$** (`prodQuadraticForm`,
   `skewDerivation_doubleExt_prod_eVec_eq_zero`,
   `isEmpty_kSymplecticStructure_doubleExt_prod`,
   `isEmpty_kSymplecticStructure_doubleExt`).
2. **The $\lambda$-oscillator Lie group $\mathrm{Osc}_\lambda$, oscillator Lie algebra
   $\mathrm{osc}(\lambda)$, quadratic double-extension isomorphism, and non-existence of
   $k$-symplectic structures** (`OscGroup`, `OscLieAlgebra`, `oscLieEquivDoubleExt`,
   `skewDerivation_osc_prod_eZero_eq_zero`, `isEmpty_kSymplecticStructure_osc_prod`,
   `isEmpty_kSymplecticStructure_osc`).
3. **Explicit $n$-symplectic structure on $\mathfrak{sl}(n, \mathbb{R})$ for $n \ge 2$ and
   necessity of $n \ge 2$** (`slnKSymplecticStructure`,
   `isEmpty_kSymplecticStructure_sl_of_lt_two`).

## Source correspondence

* Theorem 2.3 (`main.tex:483-505`).
* Oscillator group $\mathrm{Osc}_\lambda$ (`main.tex:515-517`), oscillator Lie algebra
  $\mathrm{osc}(\lambda)$ and Lorentzian quadratic metric (`main.tex:518-530`), and
  Corollary 2.3 (`main.tex:533-535`).
* Theorem 2.4 (`main.tex:548-565`).

## Formalization Notes

* In the proof of Theorem 2.3 (`main.tex:487-488`), the authors drop the $\bar{e}$-component
  $\langle D u, e \rangle \bar{e} = -\langle u, z_1 \rangle_{\mathfrak{g}} \bar{e}$ of $D u$ for
  $D(e) = \alpha e + z_1 + z_2$ ($z_1 \in \ker A$, $z_2 \in \mathfrak{h}$). Retaining it yields
  $\langle A u, v \rangle z_2 = 0$ (hence $z_2 = 0$) and
  $\langle A u, v \rangle z_1 = \langle z_1, v \rangle A u - \langle z_1, u \rangle A v$; if
  $z_1 \neq 0$, this forces $A^3 = 0$, contradicting non-nilpotency of $A$, so $z_1 = 0$ holds
  after all.
* In Theorem 2.4 (`main.tex:548-550`), positivity of the multiplicity $n - 1$ in
  $\dim \mathfrak{sl}(n, \mathbb{R}) = (n - 1)(n + 1)$ requires $n \ge 2$ (for $n = 1$,
  $\mathfrak{sl}(1, \mathbb{R}) = \{0\}$; proved in `isEmpty_kSymplecticStructure_sl_of_lt_two`).
  Moreover, `main.tex:556` tests against $E_{i, j} \notin \mathfrak{sl}(n, \mathbb{R})$ when
  $i = j$; `slnKSymplecticStructure` tests only against traceless generators $E_{i, n}$ ($i < n$)
  and $E_{\alpha, \alpha} - E_{n, n}$ ($\alpha < n$).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module

/-! ### Direct products of quadratic Lie algebras and double extensions -/

section DoubleExtProduct

@[simp]
private lemma fst_lie_prod {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂] (p q : L₁ × L₂) :
    (⁅p, q⁆).1 = ⁅p.1, q.1⁆ := (rfl)

@[simp]
private lemma snd_lie_prod {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂] (p q : L₁ × L₂) :
    (⁅p, q⁆).2 = ⁅p.2, q.2⁆ := (rfl)

/-- Orthogonal direct-sum bilinear form `(p, q) ↦ B₁ p.1 q.1 + B₂ p.2 q.2` on `L₁ × L₂`. -/
def prodQuadraticForm {K L₁ L₂ : Type*} [CommRing K] [AddCommGroup L₁] [Module K L₁]
    [AddCommGroup L₂] [Module K L₂] (B₁ : LinearMap.BilinForm K L₁)
    (B₂ : LinearMap.BilinForm K L₂) :
    LinearMap.BilinForm K (L₁ × L₂) :=
  B₁.compl₁₂ (LinearMap.fst K L₁ L₂) (LinearMap.fst K L₁ L₂) +
    B₂.compl₁₂ (LinearMap.snd K L₁ L₂) (LinearMap.snd K L₁ L₂)

@[simp]
lemma prodQuadraticForm_apply {K L₁ L₂ : Type*} [CommRing K] [AddCommGroup L₁] [Module K L₁]
    [AddCommGroup L₂] [Module K L₂] (B₁ : LinearMap.BilinForm K L₁)
    (B₂ : LinearMap.BilinForm K L₂) (p q : L₁ × L₂) :
    prodQuadraticForm B₁ B₂ p q = B₁ p.1 q.1 + B₂ p.2 q.2 := (rfl)

/-- The direct product of two quadratic Lie algebras is quadratic under `prodQuadraticForm`. -/
instance instIsQuadraticLieFormProd {K L₁ L₂ : Type*} [Field K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (B₁ : LinearMap.BilinForm K L₁) (B₂ : LinearMap.BilinForm K L₂)
    [h₁ : IsQuadraticLieForm B₁] [h₂ : IsQuadraticLieForm B₂] :
    IsQuadraticLieForm (prodQuadraticForm B₁ B₂) where
  isSymm := ⟨fun p q ↦ by simp [h₁.isSymm.eq p.1 q.1, h₂.isSymm.eq p.2 q.2]⟩
  nondegenerate := by
    have hsep : (prodQuadraticForm B₁ B₂).SeparatingLeft := by
      intro p hp
      refine Prod.ext (h₁.separatingLeft p.1 fun x ↦ ?_) (h₂.separatingLeft p.2 fun y ↦ ?_)
      · simpa using hp (x, 0)
      · simpa using hp (0, y)
    exact ⟨hsep, fun q hq ↦ hsep q fun p ↦ by
      rw [prodQuadraticForm_apply, h₁.isSymm.eq q.1 p.1, h₂.isSymm.eq q.2 p.2]
      exact hq p⟩
  lieInvariant x y z := by
    simp only [prodQuadraticForm_apply, fst_lie_prod, snd_lie_prod,
      h₁.lieInvariant x.1 y.1 z.1, h₂.lieInvariant x.2 y.2 z.2, neg_add]

/-- Let `(L, B_L)` be a finite-dimensional abelian quadratic Lie algebra over a field `K` of
characteristic zero, let `(H, B_H)` be any quadratic Lie algebra (in particular abelian), and let
`A` be a non-nilpotent skew-symmetric derivation of `(L, B_L)`. Every skew-symmetric derivation `D`
of the product quadratic Lie algebra `δ_A(L) × H` satisfies `D (e, 0) = 0`. -/
theorem skewDerivation_doubleExt_prod_eVec_eq_zero {K L H : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsLieAbelian L] [FiniteDimensional K L]
    [LieRing H] [LieAlgebra K H]
    (BL : LinearMap.BilinForm K L) [hBL : IsQuadraticLieForm BL]
    (A : skewDerivations BL) (hAnil : ¬ IsNilpotent A.1.toLinearMap)
    (BH : LinearMap.BilinForm K H) [IsQuadraticLieForm BH]
    (D : skewDerivations (prodQuadraticForm (DoubleExt.metric BL A) BH)) :
    D.1 (DoubleExt.eVec, 0) = 0 := by
  let _ : LieRing K := LieRing.ofAssociativeRing
  let M := prodQuadraticForm (DoubleExt.metric BL A) BH
  let eP : DoubleExt BL A × H := (DoubleExt.eVec, 0)
  let barP : DoubleExt BL A × H := (DoubleExt.barVec, 0)
  let inL : L →ₗ[K] DoubleExt BL A × H :=
    { toFun u := (DoubleExt.ofMid u, 0)
      map_add' u v := by ext <;> simp
      map_smul' c u := by ext <;> simp }
  have heP_center : eP ∈ LieAlgebra.center K (DoubleExt BL A × H) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro p
    refine Prod.ext ?_ (by simp [eP])
    refine DoubleExt.ext ?_ ?_ (by simp [eP])
    · simp [eP]
    · rw [fst_lie_prod, DoubleExt.mid_lie]
      simp [eP, trivial_lie_zero]
  have hDeP_center : D.1 eP ∈ LieAlgebra.center K (DoubleExt BL A × H) :=
    derivation_mem_center D.1 heP_center
  let α : K := DoubleExt.coordE (D.1 eP).1
  let z₁ : L := (D.1 eP).1.mid
  let z₂ : H := (D.1 eP).2
  have hγ : DoubleExt.coordBar (D.1 eP).1 = 0 := by
    have h0 : M (D.1 eP) eP = 0 := by
      rw [← bilinFormOfSkewDerivation_apply]
      exact (isLieTwoCocycle_bilinFormOfSkewDerivation M D).apply_self eP
    rw [prodQuadraticForm_apply, DoubleExt.metric_apply] at h0
    simpa [eP] using h0
  have hDeP_eq : D.1 eP = (DoubleExt.mk α z₁ 0, z₂) :=
    Prod.ext (DoubleExt.ext (by simp [α]) rfl hγ) rfl
  have hAz₁ : A.1 z₁ = 0 := by
    have hc := (LieModule.mem_maxTrivSubmodule K (DoubleExt BL A × H)
      (DoubleExt BL A × H) (D.1 eP)).mp hDeP_center barP
    have hmid := congrArg (fun p : DoubleExt BL A × H ↦ p.1.mid) hc
    rw [fst_lie_prod, DoubleExt.mid_lie] at hmid
    simpa [barP, hDeP_eq, trivial_lie_zero] using hmid
  have hDu_bar : ∀ u : L, DoubleExt.coordBar (D.1 (inL u)).1 = -BL z₁ u := by
    intro u
    have h := mem_skewDerivations_iff.mp D.2 (inL u) eP
    simp only [prodQuadraticForm_apply, DoubleExt.metric_apply, inL, LinearMap.coe_mk,
      AddHom.coe_mk, eP, DoubleExt.coordE_eVec, DoubleExt.mid_eVec, DoubleExt.coordBar_eVec,
      DoubleExt.coordE_ofMid, DoubleExt.mid_ofMid, DoubleExt.coordBar_ofMid, hDeP_eq,
      DoubleExt.coordE_mk, DoubleExt.mid_mk, DoubleExt.coordBar_mk,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, map_zero, LinearMap.zero_apply] at h
    rw [hBL.isSymm.eq u z₁] at h
    exact eq_neg_of_add_eq_zero_left h
  have hA_ne : A.1.toLinearMap ≠ 0 := by
    intro h0
    exact hAnil ⟨1, by rw [pow_one, h0]⟩
  have hex_BL : ∃ u₀ v₀ : L, BL (A.1 u₀) v₀ ≠ 0 := by
    have hex_u : ∃ u₀ : L, A.1 u₀ ≠ 0 := by
      by_contra! hall
      exact hA_ne (LinearMap.ext hall)
    obtain ⟨u₀, hu₀⟩ := hex_u
    by_contra! hall
    exact hu₀ (hBL.separatingLeft (A.1 u₀) (hall u₀))
  have hbr_inL : ∀ u v : L, ⁅inL u, inL v⁆ = BL (A.1 u) v • eP := by
    intro u v
    refine Prod.ext ?_ (by simp [eP, inL])
    refine DoubleExt.ext ?_ ?_ (by simp [eP, inL])
    · simp [eP, inL]
    · rw [fst_lie_prod, DoubleExt.mid_lie]
      simp [eP, inL, trivial_lie_zero]
  have hleib_uv : ∀ u v : L, D.1 (BL (A.1 u) v • eP) =
      ⁅inL u, D.1 (inL v)⁆ - ⁅inL v, D.1 (inL u)⁆ := by
    intro u v
    rw [← hbr_inL u v]
    exact D.1.leibniz' (inL u) (inL v)
  have hz₂_zero : z₂ = 0 := by
    obtain ⟨u₀, v₀, huv₀⟩ := hex_BL
    have h := congrArg Prod.snd (hleib_uv u₀ v₀)
    simp only [map_smul, hDeP_eq, Prod.smul_snd, Prod.snd_sub, snd_lie_prod, inL,
      LinearMap.coe_mk, AddHom.coe_mk, zero_lie, sub_self] at h
    exact (smul_eq_zero.mp h).resolve_left huv₀
  have hz₁_rel : ∀ u v : L, BL (A.1 u) v • z₁ = BL z₁ v • A.1 u - BL z₁ u • A.1 v := by
    intro u v
    have hDu_bar' : ∀ w : L, DoubleExt.coordBar (D.1 (DoubleExt.ofMid w, 0)).1 = -BL z₁ w :=
      hDu_bar
    have h := congrArg (fun p : DoubleExt BL A × H ↦ p.1.mid) (hleib_uv u v)
    simp only [map_smul, hDeP_eq, Prod.smul_fst, DoubleExt.mid_smul, Prod.fst_sub,
      DoubleExt.mid_sub, fst_lie_prod, DoubleExt.mid_lie, inL, LinearMap.coe_mk, AddHom.coe_mk,
      DoubleExt.mid_ofMid, DoubleExt.coordBar_ofMid, zero_smul, add_zero, zero_sub,
      trivial_lie_zero, hDu_bar', neg_smul, neg_neg] at h
    exact h
  have hz₁_zero : z₁ = 0 := by
    by_contra hz₁_ne
    obtain ⟨u₀, v₀, huv₀⟩ := hex_BL
    have hAv₀_ne : ∃ v : L, A.1 v ≠ 0 := ⟨u₀, fun h0 ↦ huv₀ (by rw [h0, map_zero]; rfl)⟩
    obtain ⟨v₁, hv₁_ne⟩ := hAv₀_ne
    have hz₁z₁ : BL z₁ z₁ = 0 := by
      have h := hz₁_rel z₁ v₁
      rw [hAz₁, map_zero, LinearMap.zero_apply, zero_smul, smul_zero, zero_sub] at h
      have h' : BL z₁ z₁ • A.1 v₁ = 0 := neg_eq_zero.mp h.symm
      exact (smul_eq_zero.mp h').resolve_right hv₁_ne
    have hex_pair : ∃ u₁ : L, BL z₁ u₁ = 1 := by
      have hex_ne : ∃ u' : L, BL z₁ u' ≠ 0 := by
        by_contra! hall
        exact hz₁_ne (hBL.separatingLeft z₁ hall)
      obtain ⟨u', hu'⟩ := hex_ne
      refine ⟨(BL z₁ u')⁻¹ • u', ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu']
    obtain ⟨u₁, hu₁⟩ := hex_pair
    let w : L := A.1 u₁
    have hAv_eq : ∀ v : L, A.1 v = BL z₁ v • w - BL w v • z₁ := by
      intro v
      have h : BL w v • z₁ = BL z₁ v • w - A.1 v := by
        simpa [w, hu₁] using hz₁_rel u₁ v
      calc A.1 v = BL z₁ v • w - (BL z₁ v • w - A.1 v) := by abel
        _ = BL z₁ v • w - BL w v • z₁ := by rw [← h]
    have hzw : BL z₁ w = 0 := by
      have h := mem_skewDerivations_iff.mp A.2 z₁ u₁
      rw [hAz₁, map_zero, LinearMap.zero_apply, zero_add] at h
      exact h
    have hAw : A.1 w = -(BL w w • z₁) := by
      rw [hAv_eq w, hzw, zero_smul, zero_sub]
    have hAAw : A.1 (A.1 w) = 0 := by
      rw [hAw, map_neg, map_smul, hAz₁, smul_zero, neg_zero]
    have hcube : A.1.toLinearMap ^ 3 = 0 := by
      ext v
      change A.1 (A.1 (A.1 v)) = 0
      have h2 : A.1 (A.1 v) = BL z₁ v • A.1 w := by
        rw [hAv_eq v, map_sub, map_smul, map_smul, hAz₁, smul_zero, sub_zero]
      rw [h2, map_smul, hAAw, smul_zero]
    exact hAnil ⟨3, hcube⟩
  have hDeP_smul : D.1 eP = α • eP := by
    rw [hDeP_eq, hz₁_zero, hz₂_zero]
    refine Prod.ext (DoubleExt.ext (by simp [eP]) (by simp [eP]) (by simp [eP])) (by simp [eP])
  have hDbar_bar : DoubleExt.coordBar (D.1 barP).1 = -α := by
    have h := mem_skewDerivations_iff.mp D.2 barP eP
    rw [hDeP_smul, map_smul, smul_eq_mul] at h
    simp only [prodQuadraticForm_apply, DoubleExt.metric_apply, barP, eP,
      DoubleExt.coordE_barVec, DoubleExt.mid_barVec, DoubleExt.coordBar_barVec,
      DoubleExt.coordE_eVec, DoubleExt.mid_eVec, DoubleExt.coordBar_eVec,
      mul_zero, mul_one, add_zero, zero_add, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let D₁ : Module.End K L :=
    { toFun u := (D.1 (inL u)).1.mid
      map_add' u v := by simp
      map_smul' c u := by simp }
  let A₀ : Module.End K L := A.1.toLinearMap
  have hcomm : A₀ * D₁ - D₁ * A₀ = α • A₀ := by
    ext u
    have hbr_bar : ⁅barP, inL u⁆ = inL (A.1 u) := by
      refine Prod.ext ?_ (by simp [barP, inL])
      refine DoubleExt.ext (by simp [barP, inL]) ?_ (by simp [barP, inL])
      rw [fst_lie_prod, DoubleExt.mid_lie]
      simp [barP, inL, trivial_lie_zero]
    have hl1 : (D.1 ⁅barP, inL u⁆).1.mid = D₁ (A.1 u) := by rw [hbr_bar]; rfl
    have hl2 : (⁅barP, D.1 (inL u)⁆).1.mid = A.1 (D₁ u) := by
      rw [fst_lie_prod, DoubleExt.mid_lie]
      simp [barP, inL, D₁, trivial_lie_zero]
    have hl3 : (⁅inL u, D.1 barP⁆).1.mid = α • A.1 u := by
      rw [fst_lie_prod, DoubleExt.mid_lie]
      simp [inL, hDbar_bar, trivial_lie_zero]
    have hl := congrArg (fun p : DoubleExt BL A × H ↦ p.1.mid) (D.1.leibniz' barP (inL u))
    simp only [Prod.fst_sub, DoubleExt.mid_sub] at hl
    change (D.1 ⁅barP, inL u⁆).1.mid = (⁅barP, D.1 (inL u)⁆).1.mid -
      (⁅inL u, D.1 barP⁆).1.mid at hl
    rw [hl1, hl2, hl3] at hl
    change A.1 (D₁ u) - D₁ (A.1 u) = α • A.1 u
    rw [hl]
    abel
  let adD : Module.End K (Module.End K L) :=
    { toFun X := X * D₁ - D₁ * X
      map_add' X Y := by simp [add_mul, mul_add]; abel
      map_smul' c X := by simp [smul_sub] }
  have hadD_pow : ∀ m : ℕ, adD (A₀ ^ (m + 1)) = (((m + 1 : ℕ) : K) * α) • (A₀ ^ (m + 1)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.cast_one, one_mul]
      exact hcomm
    | succ m ih =>
      have hexp : adD (A₀ ^ (m + 1) * A₀) = adD (A₀ ^ (m + 1)) * A₀ + A₀ ^ (m + 1) * adD A₀ := by
        change (A₀ ^ (m + 1) * A₀) * D₁ - D₁ * (A₀ ^ (m + 1) * A₀) =
          (A₀ ^ (m + 1) * D₁ - D₁ * A₀ ^ (m + 1)) * A₀ + A₀ ^ (m + 1) * (A₀ * D₁ - D₁ * A₀)
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
      rw [pow_succ, hexp, ih, show adD A₀ = α • A₀ from hcomm,
        smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
      congr 1
      push_cast
      ring
  have hα_zero : α = 0 := by
    by_contra hα_ne
    let d := Module.finrank K (Module.End K L)
    let μ : Fin (d + 1) → K := fun i ↦ ((i.1 + 1 : ℕ) : K) * α
    have hμ_inj : Function.Injective μ := by
      intro i j hij
      have hcast : ((i.1 + 1 : ℕ) : K) = ((j.1 + 1 : ℕ) : K) := mul_right_cancel₀ hα_ne hij
      have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hcast
      exact Fin.ext (by omega)
    let v : Fin (d + 1) → Module.End K L := fun i ↦ A₀ ^ (i.1 + 1)
    have hv_eig : ∀ i : Fin (d + 1), adD.HasEigenvector (μ i) (v i) := by
      intro i
      refine ⟨Module.End.mem_eigenspace_iff.mpr (hadD_pow i.1), ?_⟩
      intro h0
      exact hAnil ⟨i.1 + 1, h0⟩
    have hli := Module.End.eigenvectors_linearIndependent' adD μ hμ_inj v hv_eig
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [hDeP_smul, hα_zero, zero_smul]

/-- For a finite-dimensional abelian real quadratic Lie algebra `(L, B_L)`, any real quadratic
Lie algebra `(H, B_H)` (in particular abelian), and any non-nilpotent skew-symmetric derivation `A`
of `(L, B_L)`, `δ_A(L) × H` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_doubleExt_prod {L H : Type*}
    [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L] [FiniteDimensional ℝ L]
    [LieRing H] [LieAlgebra ℝ H]
    (BL : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm BL]
    (A : skewDerivations BL) (hAnil : ¬ IsNilpotent A.1.toLinearMap)
    (BH : LinearMap.BilinForm ℝ H) [IsQuadraticLieForm BH] (k : ℕ) :
    IsEmpty (KSymplecticStructure k (DoubleExt BL A × H)) := by
  refine ⟨fun S ↦ ?_⟩
  let M := prodQuadraticForm (DoubleExt.metric BL A) BH
  let eP : DoubleExt BL A × H := (DoubleExt.eVec, 0)
  have heP_ne : eP ≠ 0 := by
    intro h
    have h1 : DoubleExt.coordE (DoubleExt.eVec : DoubleExt BL A) =
        DoubleExt.coordE (0 : DoubleExt BL A) :=
      congrArg (fun p : DoubleExt BL A × H ↦ DoubleExt.coordE p.1) h
    simp at h1
  have hmem : eP ∈ ⨅ α, LinearMap.ker (S.skewDerivation M α).1.toLinearMap := by
    rw [Submodule.mem_iInf]
    intro α
    rw [LinearMap.mem_ker]
    exact skewDerivation_doubleExt_prod_eVec_eq_zero BL A hAnil BH (S.skewDerivation M α)
  rw [S.iInf_ker_skewDerivation_eq_bot M, Submodule.mem_bot] at hmem
  exact heP_ne hmem

/-- Single-factor consequence: for any finite-dimensional abelian real quadratic Lie algebra
`(L, B_L)` and non-nilpotent skew-symmetric derivation `A`, `δ_A(L)` admits no $k$-symplectic
structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_doubleExt {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L] [FiniteDimensional ℝ L]
    (BL : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm BL]
    (A : skewDerivations BL) (hAnil : ¬ IsNilpotent A.1.toLinearMap) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (DoubleExt BL A)) := by
  refine ⟨fun S ↦ ?_⟩
  let Z := Fin 0 → ℝ
  let _ : LieRing Z := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ Z := inferInstance
  have _ : IsLieAbelian Z := ⟨fun x y ↦ Subsingleton.elim _ _⟩
  let BZ : LinearMap.BilinForm ℝ Z := 0
  have _ : IsQuadraticLieForm BZ :=
    { isSymm := ⟨fun _ _ ↦ rfl⟩
      nondegenerate := ⟨fun x _ ↦ Subsingleton.elim x 0, fun x _ ↦ Subsingleton.elim x 0⟩
      lieInvariant := fun _ _ _ ↦ by simp [BZ] }
  let e : DoubleExt BL A ≃ₗ⁅ℝ⁆ DoubleExt BL A × Z :=
    { toFun x := (x, 0)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp
      map_lie' := Prod.ext rfl (Subsingleton.elim _ _)
      invFun p := p.1
      left_inv _ := rfl
      right_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2) }
  exact (isEmpty_kSymplecticStructure_doubleExt_prod BL A hAnil BZ k).false (S.map e)

end DoubleExtProduct

/-! ### Oscillator Lie group and oscillator Lie algebra -/

section Oscillator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Underlying carrier `ℝ × ℝ × ℂ^n` of Streater's `(2n + 2)`-dimensional $\lambda$-oscillator
group $\mathrm{Osc}_\lambda$. -/
@[ext]
structure OscGroup (n : ℕ) (_lam : Fin n → ℝ) where
  /-- First real parameter `t`. -/
  t : ℝ
  /-- Central real parameter `s`. -/
  s : ℝ
  /-- Complex vector parameter `z ∈ ℂ^n`. -/
  z : Fin n → ℂ

namespace OscGroup

variable {n : ℕ} {lam : Fin n → ℝ}

/-- Group multiplication on `OscGroup n lam`:
`(t, s, z) * (t', s', z') = (t + t', s + s' + 1/2 ∑_j Im(conj(z_j) e^{i t λ_j} z'_j),
z_j + e^{i t λ_j} z'_j)`. -/
instance : Mul (OscGroup n lam) where
  mul g g' :=
    { t := g.t + g'.t
      s := g.s + g'.s + (1 / 2 : ℝ) *
        ∑ j : Fin n,
          (starRingEnd ℂ (g.z j) * Complex.exp (Complex.I * ↑(g.t * lam j)) * g'.z j).im
      z := fun j ↦ g.z j + Complex.exp (Complex.I * ↑(g.t * lam j)) * g'.z j }

instance : One (OscGroup n lam) where
  one := ⟨0, 0, 0⟩

instance : Inv (OscGroup n lam) where
  inv g := ⟨-g.t, -g.s, fun j ↦ -Complex.exp (-Complex.I * ↑(g.t * lam j)) * g.z j⟩

@[simp] lemma mul_t (g g' : OscGroup n lam) : (g * g').t = g.t + g'.t := by rfl
@[simp] lemma mul_s (g g' : OscGroup n lam) :
    (g * g').s = g.s + g'.s + (1 / 2 : ℝ) * ∑ j : Fin n,
      (starRingEnd ℂ (g.z j) * Complex.exp (Complex.I * ↑(g.t * lam j)) * g'.z j).im := by rfl
@[simp] lemma mul_z (g g' : OscGroup n lam) (j : Fin n) :
    (g * g').z j = g.z j + Complex.exp (Complex.I * ↑(g.t * lam j)) * g'.z j := by rfl
@[simp] lemma one_t : (1 : OscGroup n lam).t = 0 := by rfl
@[simp] lemma one_s : (1 : OscGroup n lam).s = 0 := by rfl
@[simp] lemma one_z (j : Fin n) : (1 : OscGroup n lam).z j = 0 := by rfl
@[simp] lemma inv_t (g : OscGroup n lam) : g⁻¹.t = -g.t := by rfl
@[simp] lemma inv_s (g : OscGroup n lam) : g⁻¹.s = -g.s := by rfl
@[simp] lemma inv_z (g : OscGroup n lam) (j : Fin n) :
    g⁻¹.z j = -Complex.exp (-Complex.I * ↑(g.t * lam j)) * g.z j := by rfl

/-- `OscGroup n lam` is a group under the oscillator group law. -/
instance : Group (OscGroup n lam) where
  mul_assoc a b c := by
    refine OscGroup.ext (add_assoc _ _ _) ?_ (funext fun j ↦ ?_)
    · have hterm : ∀ j : Fin n,
          (starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) * b.z j).im +
          (starRingEnd ℂ (a.z j + Complex.exp (Complex.I * ↑(a.t * lam j)) * b.z j) *
            Complex.exp (Complex.I * ↑((a.t + b.t) * lam j)) * c.z j).im =
          (starRingEnd ℂ (b.z j) * Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j).im +
          (starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) *
            (b.z j + Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j)).im := by
        intro j
        have hexp_add : Complex.exp (Complex.I * ↑((a.t + b.t) * lam j)) =
            Complex.exp (Complex.I * ↑(a.t * lam j)) *
              Complex.exp (Complex.I * ↑(b.t * lam j)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * ↑(a.t * lam j))) =
            Complex.exp (-Complex.I * ↑(a.t * lam j)) := by
          rw [← Complex.exp_conj]
          congr 1
          simp
        have hexp_cancel : Complex.exp (-Complex.I * ↑(a.t * lam j)) *
            Complex.exp (Complex.I * ↑(a.t * lam j)) = 1 := by
          rw [← Complex.exp_add]
          have h0 : -Complex.I * ↑(a.t * lam j) + Complex.I * ↑(a.t * lam j) = 0 := by ring
          rw [h0, Complex.exp_zero]
        have hinside :
            starRingEnd ℂ (a.z j + Complex.exp (Complex.I * ↑(a.t * lam j)) * b.z j) *
              Complex.exp (Complex.I * ↑((a.t + b.t) * lam j)) * c.z j =
            starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) *
              (Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j) +
            starRingEnd ℂ (b.z j) * Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j := by
          rw [map_add, map_mul, hconj_exp, hexp_add]
          calc (starRingEnd ℂ (a.z j) + Complex.exp (-Complex.I * ↑(a.t * lam j)) *
                  starRingEnd ℂ (b.z j)) *
                (Complex.exp (Complex.I * ↑(a.t * lam j)) *
                  Complex.exp (Complex.I * ↑(b.t * lam j))) * c.z j
              = starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) *
                  (Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j) +
                starRingEnd ℂ (b.z j) *
                  (Complex.exp (-Complex.I * ↑(a.t * lam j)) *
                    Complex.exp (Complex.I * ↑(a.t * lam j))) *
                  Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j := by ring
            _ = _ := by rw [hexp_cancel, mul_one]
        have hrhs :
            starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) *
              (b.z j + Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j) =
            starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) * b.z j +
              starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) *
                (Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j) := by ring
        rw [hinside, hrhs, Complex.add_im, Complex.add_im]
        ring
      simp only [mul_s, mul_t, mul_z]
      have hsum : ∑ j : Fin n,
            ((starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) * b.z j).im +
              (starRingEnd ℂ (a.z j + Complex.exp (Complex.I * ↑(a.t * lam j)) * b.z j) *
                Complex.exp (Complex.I * ↑((a.t + b.t) * lam j)) * c.z j).im) =
          ∑ j : Fin n,
            ((starRingEnd ℂ (b.z j) * Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j).im +
              (starRingEnd ℂ (a.z j) * Complex.exp (Complex.I * ↑(a.t * lam j)) *
                (b.z j + Complex.exp (Complex.I * ↑(b.t * lam j)) * c.z j)).im) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
      linarith
    · simp only [mul_z, mul_t]
      rw [mul_add, ← mul_assoc, ← Complex.exp_add]
      have h : Complex.I * ↑((a.t + b.t) * lam j) =
          Complex.I * ↑(a.t * lam j) + Complex.I * ↑(b.t * lam j) := by
        push_cast; ring
      rw [h]
      ring
  one_mul a := by
    refine OscGroup.ext (zero_add _) ?_ (funext fun j ↦ ?_)
    · simp [mul_s]
    · simp [mul_z]
  mul_one a := by
    refine OscGroup.ext (add_zero _) ?_ (funext fun j ↦ ?_)
    · simp [mul_s]
    · simp [mul_z]
  inv_mul_cancel a := by
    refine OscGroup.ext (neg_add_cancel _) ?_ (funext fun j ↦ ?_)
    · simp only [mul_s, inv_t, inv_s, inv_z, one_s]
      have hsum : ∑ j : Fin n,
          (starRingEnd ℂ (-Complex.exp (-Complex.I * ↑(a.t * lam j)) * a.z j) *
            Complex.exp (Complex.I * ↑(-a.t * lam j)) * a.z j).im = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * ↑(a.t * lam j))) =
            Complex.exp (Complex.I * ↑(a.t * lam j)) := by
          rw [← Complex.exp_conj]
          congr 1
          simp
        have hexp : Complex.exp (Complex.I * ↑(a.t * lam j)) *
            Complex.exp (Complex.I * ↑(-a.t * lam j)) = 1 := by
          rw [← Complex.exp_add]
          have h0 : Complex.I * ↑(a.t * lam j) + Complex.I * ↑(-a.t * lam j) = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero]
        have hprod : starRingEnd ℂ (-Complex.exp (-Complex.I * ↑(a.t * lam j)) * a.z j) *
            Complex.exp (Complex.I * ↑(-a.t * lam j)) * a.z j =
            -(starRingEnd ℂ (a.z j) * a.z j) := by
          rw [map_mul, map_neg, hconj]
          calc -Complex.exp (Complex.I * ↑(a.t * lam j)) * starRingEnd ℂ (a.z j) *
                  Complex.exp (Complex.I * ↑(-a.t * lam j)) * a.z j
              = -(starRingEnd ℂ (a.z j) *
                  (Complex.exp (Complex.I * ↑(a.t * lam j)) *
                    Complex.exp (Complex.I * ↑(-a.t * lam j))) * a.z j) := by ring
            _ = _ := by rw [hexp, mul_one]
        rw [hprod, Complex.neg_im]
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hsum, mul_zero, add_zero, neg_add_cancel]
    · simp only [mul_z, inv_t, inv_z, one_z]
      have hexp : Complex.exp (Complex.I * ↑(-a.t * lam j)) =
          Complex.exp (-Complex.I * ↑(a.t * lam j)) := by
        congr 1; push_cast; ring
      rw [hexp]
      ring

end OscGroup

/-- Carrier of the `(2n + 2)`-dimensional oscillator Lie algebra `osc(λ)` with basis
`{e_{-1}, e_0, e_i, ě_i}_{i : Fin n}`. -/
@[ext]
structure OscLieAlgebra (n : ℕ) (_lam : Fin n → ℝ) where
  /-- Coordinate `x_{-1}` along `e_{-1}`. -/
  coordNegOne : ℝ
  /-- Central coordinate `x_0` along `e_0`. -/
  coordZero : ℝ
  /-- Coordinates `x_i` along `e_i` (`i : Fin n`). -/
  coordE : Fin n → ℝ
  /-- Coordinates `y_i` along `ě_i` (`i : Fin n`). -/
  coordCheck : Fin n → ℝ

namespace OscLieAlgebra

variable {n : ℕ} {lam : Fin n → ℝ}

instance : Zero (OscLieAlgebra n lam) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (OscLieAlgebra n lam) :=
  ⟨fun x y ↦ ⟨x.coordNegOne + y.coordNegOne, x.coordZero + y.coordZero,
    x.coordE + y.coordE, x.coordCheck + y.coordCheck⟩⟩
instance : Neg (OscLieAlgebra n lam) :=
  ⟨fun x ↦ ⟨-x.coordNegOne, -x.coordZero, -x.coordE, -x.coordCheck⟩⟩
instance : Sub (OscLieAlgebra n lam) :=
  ⟨fun x y ↦ ⟨x.coordNegOne - y.coordNegOne, x.coordZero - y.coordZero,
    x.coordE - y.coordE, x.coordCheck - y.coordCheck⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (OscLieAlgebra n lam) :=
  ⟨fun c x ↦ ⟨c • x.coordNegOne, c • x.coordZero, c • x.coordE, c • x.coordCheck⟩⟩

@[simp] lemma coordNegOne_zero : (0 : OscLieAlgebra n lam).coordNegOne = 0 := by rfl
@[simp] lemma coordZero_zero : (0 : OscLieAlgebra n lam).coordZero = 0 := by rfl
@[simp] lemma coordE_zero : (0 : OscLieAlgebra n lam).coordE = 0 := by rfl
@[simp] lemma coordCheck_zero : (0 : OscLieAlgebra n lam).coordCheck = 0 := by rfl
@[simp] lemma coordNegOne_add (x y : OscLieAlgebra n lam) :
    (x + y).coordNegOne = x.coordNegOne + y.coordNegOne := by rfl
@[simp] lemma coordZero_add (x y : OscLieAlgebra n lam) :
    (x + y).coordZero = x.coordZero + y.coordZero := by rfl
@[simp] lemma coordE_add (x y : OscLieAlgebra n lam) :
    (x + y).coordE = x.coordE + y.coordE := by rfl
@[simp] lemma coordCheck_add (x y : OscLieAlgebra n lam) :
    (x + y).coordCheck = x.coordCheck + y.coordCheck := by rfl
@[simp] lemma coordNegOne_neg (x : OscLieAlgebra n lam) :
    (-x).coordNegOne = -x.coordNegOne := by rfl
@[simp] lemma coordZero_neg (x : OscLieAlgebra n lam) : (-x).coordZero = -x.coordZero := by rfl
@[simp] lemma coordE_neg (x : OscLieAlgebra n lam) : (-x).coordE = -x.coordE := by rfl
@[simp] lemma coordCheck_neg (x : OscLieAlgebra n lam) : (-x).coordCheck = -x.coordCheck := by rfl
@[simp] lemma coordNegOne_sub (x y : OscLieAlgebra n lam) :
    (x - y).coordNegOne = x.coordNegOne - y.coordNegOne := by rfl
@[simp] lemma coordZero_sub (x y : OscLieAlgebra n lam) :
    (x - y).coordZero = x.coordZero - y.coordZero := by rfl
@[simp] lemma coordE_sub (x y : OscLieAlgebra n lam) :
    (x - y).coordE = x.coordE - y.coordE := by rfl
@[simp] lemma coordCheck_sub (x y : OscLieAlgebra n lam) :
    (x - y).coordCheck = x.coordCheck - y.coordCheck := by rfl
@[simp] lemma coordNegOne_smul {S : Type*} [SMul S ℝ] (c : S) (x : OscLieAlgebra n lam) :
    (c • x).coordNegOne = c • x.coordNegOne := by rfl
@[simp] lemma coordZero_smul {S : Type*} [SMul S ℝ] (c : S) (x : OscLieAlgebra n lam) :
    (c • x).coordZero = c • x.coordZero := by rfl
@[simp] lemma coordE_smul {S : Type*} [SMul S ℝ] (c : S) (x : OscLieAlgebra n lam) :
    (c • x).coordE = c • x.coordE := by rfl
@[simp] lemma coordCheck_smul {S : Type*} [SMul S ℝ] (c : S) (x : OscLieAlgebra n lam) :
    (c • x).coordCheck = c • x.coordCheck := by rfl

/-- Central basis vector `e_0` of `OscLieAlgebra n lam`. -/
@[expose] def eZero : OscLieAlgebra n lam := ⟨0, 1, 0, 0⟩

/-- Derivation basis vector `e_{-1}` of `OscLieAlgebra n lam`. -/
@[expose] def eNegOne : OscLieAlgebra n lam := ⟨1, 0, 0, 0⟩

instance : AddCommGroup (OscLieAlgebra n lam) where
  add_assoc _ _ _ := OscLieAlgebra.ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := OscLieAlgebra.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := OscLieAlgebra.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := OscLieAlgebra.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := OscLieAlgebra.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := OscLieAlgebra.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)

instance : Module ℝ (OscLieAlgebra n lam) where
  one_smul _ := OscLieAlgebra.ext (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul r s _ := OscLieAlgebra.ext (mul_smul r s _) (mul_smul r s _)
    (mul_smul r s _) (mul_smul r s _)
  smul_zero r := OscLieAlgebra.ext (smul_zero r) (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r _ _ := OscLieAlgebra.ext (smul_add r _ _) (smul_add r _ _)
    (smul_add r _ _) (smul_add r _ _)
  add_smul r s _ := OscLieAlgebra.ext (add_smul r s _) (add_smul r s _)
    (add_smul r s _) (add_smul r s _)
  zero_smul _ := OscLieAlgebra.ext (zero_smul ℝ _) (zero_smul ℝ _)
    (zero_smul ℝ _) (zero_smul ℝ _)

/-- Linear equivalence `OscLieAlgebra n lam ≃ₗ[ℝ] ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)`. -/
def linearEquivProd : OscLieAlgebra n lam ≃ₗ[ℝ] ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) where
  toFun x := (x.coordNegOne, x.coordZero, x.coordE, x.coordCheck)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ (OscLieAlgebra n lam) :=
  Module.Finite.equiv (linearEquivProd (n := n) (lam := lam)).symm

/-- Bracket on `osc(λ)`: `[e_{-1}, e_i] = λ_i ě_i`, `[e_{-1}, ě_i] = -λ_i e_i`,
`[e_i, ě_i] = e_0`. -/
instance : Bracket (OscLieAlgebra n lam) (OscLieAlgebra n lam) where
  bracket x y :=
    { coordNegOne := 0
      coordZero := ∑ i : Fin n, (x.coordE i * y.coordCheck i - x.coordCheck i * y.coordE i)
      coordE := fun i ↦ -lam i * (x.coordNegOne * y.coordCheck i - y.coordNegOne * x.coordCheck i)
      coordCheck := fun i ↦ lam i * (x.coordNegOne * y.coordE i - y.coordNegOne * x.coordE i) }

@[simp] lemma coordNegOne_lie (x y : OscLieAlgebra n lam) : ⁅x, y⁆.coordNegOne = 0 := (rfl)
@[simp] lemma coordZero_lie (x y : OscLieAlgebra n lam) :
    ⁅x, y⁆.coordZero =
      ∑ i : Fin n, (x.coordE i * y.coordCheck i - x.coordCheck i * y.coordE i) := (rfl)
@[simp] lemma coordE_lie (x y : OscLieAlgebra n lam) (i : Fin n) :
    ⁅x, y⁆.coordE i =
      -lam i * (x.coordNegOne * y.coordCheck i - y.coordNegOne * x.coordCheck i) := (rfl)
@[simp] lemma coordCheck_lie (x y : OscLieAlgebra n lam) (i : Fin n) :
    ⁅x, y⁆.coordCheck i =
      lam i * (x.coordNegOne * y.coordE i - y.coordNegOne * x.coordE i) := (rfl)

instance : LieRing (OscLieAlgebra n lam) where
  add_lie x y z := by
    refine OscLieAlgebra.ext (by simp) ?_ (funext fun i ↦ by simp; ring)
      (funext fun i ↦ by simp; ring)
    simp only [coordZero_lie, coordZero_add, coordE_add, coordCheck_add, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  lie_add x y z := by
    refine OscLieAlgebra.ext (by simp) ?_ (funext fun i ↦ by simp; ring)
      (funext fun i ↦ by simp; ring)
    simp only [coordZero_lie, coordZero_add, coordE_add, coordCheck_add, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  lie_self x := by
    refine OscLieAlgebra.ext (by simp) ?_ (funext fun i ↦ by simp)
      (funext fun i ↦ by simp)
    simp only [coordZero_lie, coordZero_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  leibniz_lie x y z := by
    refine OscLieAlgebra.ext (by simp) ?_ (funext fun i ↦ by simp; ring)
      (funext fun i ↦ by simp; ring)
    simp only [coordZero_lie, coordZero_add, coordE_lie, coordCheck_lie,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

instance : LieAlgebra ℝ (OscLieAlgebra n lam) where
  lie_smul c x y := by
    refine OscLieAlgebra.ext (by simp) ?_ (funext fun i ↦ by simp; ring)
      (funext fun i ↦ by simp; ring)
    simp only [coordZero_lie, coordZero_smul, coordE_smul, coordCheck_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lorentzian quadratic metric on `osc(λ)` polarized from
`⟨x, x⟩ = 2 x_{-1} x_0 + ∑_i (1 / λ_i) (x_i^2 + y_i^2)`. -/
def metric (lam : Fin n → ℝ) : LinearMap.BilinForm ℝ (OscLieAlgebra n lam) where
  toFun x :=
    { toFun y := x.coordNegOne * y.coordZero + x.coordZero * y.coordNegOne +
        ∑ i : Fin n, (1 / lam i) * (x.coordE i * y.coordE i + x.coordCheck i * y.coordCheck i)
      map_add' y₁ y₂ := by
        simp only [coordZero_add, coordNegOne_add, coordE_add, coordCheck_add, Pi.add_apply]
        have hs : ∑ i : Fin n, (1 / lam i) *
              (x.coordE i * (y₁.coordE i + y₂.coordE i) +
                x.coordCheck i * (y₁.coordCheck i + y₂.coordCheck i)) =
            ∑ i : Fin n, ((1 / lam i) * (x.coordE i * y₁.coordE i +
                x.coordCheck i * y₁.coordCheck i) +
              (1 / lam i) * (x.coordE i * y₂.coordE i + x.coordCheck i * y₂.coordCheck i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hs, Finset.sum_add_distrib]
        ring
      map_smul' c y := by
        simp only [coordZero_smul, coordNegOne_smul, coordE_smul, coordCheck_smul, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        have hs : ∑ i : Fin n, (1 / lam i) * (x.coordE i * (c * y.coordE i) +
              x.coordCheck i * (c * y.coordCheck i)) =
            ∑ i : Fin n, c * ((1 / lam i) * (x.coordE i * y.coordE i +
              x.coordCheck i * y.coordCheck i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hs, ← Finset.mul_sum]
        ring }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, coordNegOne_add,
      coordZero_add, coordE_add, coordCheck_add, Pi.add_apply]
    have hs : ∑ i : Fin n, (1 / lam i) * ((x₁.coordE i + x₂.coordE i) * y.coordE i +
          (x₁.coordCheck i + x₂.coordCheck i) * y.coordCheck i) =
        ∑ i : Fin n, ((1 / lam i) * (x₁.coordE i * y.coordE i + x₁.coordCheck i * y.coordCheck i) +
          (1 / lam i) * (x₂.coordE i * y.coordE i + x₂.coordCheck i * y.coordCheck i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      coordNegOne_smul, coordZero_smul, coordE_smul, coordCheck_smul, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i : Fin n, (1 / lam i) * ((c * x.coordE i) * y.coordE i +
          (c * x.coordCheck i) * y.coordCheck i) =
        c * ∑ i : Fin n, (1 / lam i) * (x.coordE i * y.coordE i + x.coordCheck i * y.coordCheck i)
        := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs]
    ring

@[simp]
lemma metric_apply (lam : Fin n → ℝ) (x y : OscLieAlgebra n lam) :
    metric lam x y = x.coordNegOne * y.coordZero + x.coordZero * y.coordNegOne +
      ∑ i : Fin n, (1 / lam i) * (x.coordE i * y.coordE i + x.coordCheck i * y.coordCheck i) :=
  (rfl)

end OscLieAlgebra

/-- Abelian Euclidean base carrier `ℝ^{2n} = (Fin n → ℝ) × (Fin n → ℝ)` underlying `osc(λ)`. -/
@[ext]
structure OscBase (n : ℕ) where
  /-- First `n` coordinates `(x₁, …, xₙ)`. -/
  fst : Fin n → ℝ
  /-- Second `n` coordinates `(y₁, …, yₙ)`. -/
  snd : Fin n → ℝ

namespace OscBase

variable {n : ℕ}

instance : Zero (OscBase n) := ⟨⟨0, 0⟩⟩
instance : Add (OscBase n) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance : Neg (OscBase n) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
instance : Sub (OscBase n) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (OscBase n) :=
  ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩

@[simp] lemma fst_zero : (0 : OscBase n).fst = 0 := by rfl
@[simp] lemma snd_zero : (0 : OscBase n).snd = 0 := by rfl
@[simp] lemma fst_add (u v : OscBase n) : (u + v).fst = u.fst + v.fst := by rfl
@[simp] lemma snd_add (u v : OscBase n) : (u + v).snd = u.snd + v.snd := by rfl
@[simp] lemma fst_neg (u : OscBase n) : (-u).fst = -u.fst := by rfl
@[simp] lemma snd_neg (u : OscBase n) : (-u).snd = -u.snd := by rfl
@[simp] lemma fst_sub (u v : OscBase n) : (u - v).fst = u.fst - v.fst := by rfl
@[simp] lemma snd_sub (u v : OscBase n) : (u - v).snd = u.snd - v.snd := by rfl
@[simp] lemma fst_smul {S : Type*} [SMul S ℝ] (c : S) (u : OscBase n) :
    (c • u).fst = c • u.fst := by rfl
@[simp] lemma snd_smul {S : Type*} [SMul S ℝ] (c : S) (u : OscBase n) :
    (c • u).snd = c • u.snd := by rfl

instance : AddCommGroup (OscBase n) where
  add_assoc _ _ _ := OscBase.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := OscBase.ext (zero_add _) (zero_add _)
  add_zero _ := OscBase.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := OscBase.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := OscBase.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := OscBase.ext (add_comm _ _) (add_comm _ _)

instance : Module ℝ (OscBase n) where
  one_smul _ := OscBase.ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul r s _ := OscBase.ext (mul_smul r s _) (mul_smul r s _)
  smul_zero r := OscBase.ext (smul_zero r) (smul_zero r)
  smul_add r _ _ := OscBase.ext (smul_add r _ _) (smul_add r _ _)
  add_smul r s _ := OscBase.ext (add_smul r s _) (add_smul r s _)
  zero_smul _ := OscBase.ext (zero_smul ℝ _) (zero_smul ℝ _)

/-- Linear equivalence `OscBase n ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ)`. -/
def equivProd : OscBase n ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toFun u := (u.fst, u.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ (OscBase n) := Module.Finite.equiv (equivProd (n := n)).symm

instance : LieRing (OscBase n) where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add 0).symm
  lie_add _ _ _ := (zero_add 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add 0).symm

instance : LieAlgebra ℝ (OscBase n) where
  lie_smul _ _ _ := (smul_zero _).symm

instance : IsLieAbelian (OscBase n) := ⟨fun _ _ ↦ rfl⟩

/-- Weighted inner product `∑_i (1 / λ_i) (u_i v_i + ǔ_i v̌_i)` on `OscBase n`. -/
def metric (lam : Fin n → ℝ) : LinearMap.BilinForm ℝ (OscBase n) where
  toFun u :=
    { toFun v := ∑ i : Fin n, (1 / lam i) * (u.fst i * v.fst i + u.snd i * v.snd i)
      map_add' v₁ v₂ := by
        simp only [fst_add, snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' c v := by
        simp only [fst_smul, snd_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, fst_add, snd_add,
      Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      fst_smul, snd_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
lemma metric_apply (lam : Fin n → ℝ) (u v : OscBase n) :
    metric lam u v = ∑ i : Fin n, (1 / lam i) * (u.fst i * v.fst i + u.snd i * v.snd i) := (rfl)

/-- When all `λ_i ≠ 0`, `OscBase.metric lam` is a quadratic metric on the abelian Lie algebra
`OscBase n`. -/
abbrev isQuadraticLieFormMetric {lam : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    IsQuadraticLieForm (metric lam) where
  isSymm := ⟨fun u v ↦ by
    rw [metric_apply, metric_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring⟩
  nondegenerate := by
    have hsep : (metric lam).SeparatingLeft := by
      intro u hu
      refine OscBase.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · have hj := hu ⟨Pi.single j 1, 0⟩
        simp only [metric_apply, Pi.zero_apply, mul_zero, add_zero, Pi.single_apply, mul_ite,
          mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
        exact (mul_eq_zero.mp hj).resolve_left (one_div_ne_zero (hlam j))
      · have hj := hu ⟨0, Pi.single j 1⟩
        simp only [metric_apply, Pi.zero_apply, mul_zero, zero_add, Pi.single_apply, mul_ite,
          mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
        exact (mul_eq_zero.mp hj).resolve_left (one_div_ne_zero (hlam j))
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      have hsymm : metric lam v u = metric lam u v := by
        rw [metric_apply, metric_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsymm]
      exact hv u⟩
  lieInvariant _ _ _ := by simp [trivial_lie_zero]

/-- Block-diagonal skew-symmetric derivation `A = Diag([[0, -λ_i], [λ_i, 0]])` on `OscBase n`. -/
@[expose] def skewDeriv (lam : Fin n → ℝ) : skewDerivations (metric lam) :=
  skewDerivationOfAbelian (metric lam)
    { toFun u := ⟨fun i ↦ -lam i * u.snd i, fun i ↦ lam i * u.fst i⟩
      map_add' u v := OscBase.ext (funext fun i ↦ by simp; ring)
        (funext fun i ↦ by simp; ring)
      map_smul' c u := OscBase.ext (funext fun i ↦ by simp; ring)
        (funext fun i ↦ by simp; ring) }
    fun u v ↦ by
      simp only [metric_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by ring

@[simp]
lemma fst_skewDeriv (lam : Fin n → ℝ) (u : OscBase n) (i : Fin n) :
    ((skewDeriv lam).1 u).fst i = -lam i * u.snd i := by rfl

@[simp]
lemma snd_skewDeriv (lam : Fin n → ℝ) (u : OscBase n) (i : Fin n) :
    ((skewDeriv lam).1 u).snd i = lam i * u.fst i := by rfl

/-- When `0 < n` and all `λ_i ≠ 0`, `OscBase.skewDeriv lam` is not nilpotent. -/
theorem not_isNilpotent_skewDeriv {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, lam i ≠ 0) :
    ¬ IsNilpotent (skewDeriv lam).1.toLinearMap := by
  rintro ⟨m, hm⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let u₀ : OscBase n := ⟨Pi.single i₀ 1, 0⟩
  let A₀ := (skewDeriv lam).1.toLinearMap
  have hsq : A₀ (A₀ u₀) = -(lam i₀ ^ 2) • u₀ := by
    refine OscBase.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · by_cases hj : j = i₀
      · subst hj; simp [A₀, u₀]; ring
      · simp [A₀, u₀, Pi.single_eq_of_ne hj]
    · simp [A₀, u₀]
  have hpow2 : ∀ r : ℕ, (A₀ ^ (2 * r)) u₀ = (-(lam i₀ ^ 2)) ^ r • u₀ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hstep : A₀ ^ (2 * r + 2) = A₀ ^ (2 * r) * (A₀ * A₀) := by rw [pow_add, sq]
      rw [h2, hstep, Module.End.mul_eq_comp, LinearMap.comp_apply,
        Module.End.mul_eq_comp, LinearMap.comp_apply, hsq, map_smul, ih, smul_smul]
      congr 1
      ring
  have hzero : (A₀ ^ (2 * m)) u₀ = 0 := by
    rw [two_mul, pow_add, hm, zero_mul, LinearMap.zero_apply]
  rw [hpow2 m] at hzero
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg OscBase.fst h) i₀
    simp [u₀] at h1
  have hpow_eq0 : (-(lam i₀ ^ 2)) ^ m = 0 := (smul_eq_zero.mp hzero).resolve_right hu₀_ne
  have hlam0 : -(lam i₀ ^ 2) = 0 := eq_zero_of_pow_eq_zero hpow_eq0
  exact hlam i₀ (sq_eq_zero_iff.mp (neg_eq_zero.mp hlam0))

end OscBase

/-- Explicit Lie algebra isomorphism `osc(λ) ≃ₗ⁅ℝ⁆ δ_A(ℝ^{2n})` identifying `osc(λ)` with the
double extension of `OscBase n` by `OscBase.skewDeriv lam`. -/
def oscLieEquivDoubleExt {n : ℕ} {lam : Fin n → ℝ} [IsQuadraticLieForm (OscBase.metric lam)]
    (hlam : ∀ i, lam i ≠ 0) :
    OscLieAlgebra n lam ≃ₗ⁅ℝ⁆ DoubleExt (OscBase.metric lam) (OscBase.skewDeriv lam) where
  toFun x := DoubleExt.mk x.coordZero ⟨x.coordE, x.coordCheck⟩ x.coordNegOne
  map_add' _ _ := DoubleExt.ext (by simp) (OscBase.ext (by simp) (by simp)) (by simp)
  map_smul' _ _ := DoubleExt.ext (by simp) (OscBase.ext (by simp) (by simp)) (by simp)
  map_lie' {x y} := by
    refine DoubleExt.ext ?_ ?_ (by simp)
    · simp only [DoubleExt.coordE_mk, OscLieAlgebra.coordZero_lie, DoubleExt.coordE_lie,
        DoubleExt.mid_mk, OscBase.metric_apply, OscBase.fst_skewDeriv, OscBase.snd_skewDeriv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli := hlam i
      field_simp [hli]
      ring
    · refine OscBase.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · rw [DoubleExt.mid_lie]; simp [trivial_lie_zero]; ring
      · rw [DoubleExt.mid_lie]; simp [trivial_lie_zero]; ring
  invFun z := ⟨DoubleExt.coordBar z, DoubleExt.coordE z, z.mid.fst, z.mid.snd⟩
  left_inv _ := by ext <;> simp
  right_inv z := DoubleExt.ext (by simp) (OscBase.ext (by simp) (by simp)) (by simp)

@[simp]
lemma coordE_oscLieEquivDoubleExt {n : ℕ} {lam : Fin n → ℝ}
    [IsQuadraticLieForm (OscBase.metric lam)] (hlam : ∀ i, lam i ≠ 0)
    (x : OscLieAlgebra n lam) :
    DoubleExt.coordE (oscLieEquivDoubleExt hlam x) = x.coordZero := by
  cases x
  simp [oscLieEquivDoubleExt]

@[simp]
lemma mid_oscLieEquivDoubleExt {n : ℕ} {lam : Fin n → ℝ}
    [IsQuadraticLieForm (OscBase.metric lam)] (hlam : ∀ i, lam i ≠ 0)
    (x : OscLieAlgebra n lam) :
    (oscLieEquivDoubleExt hlam x).mid = ⟨x.coordE, x.coordCheck⟩ := by
  cases x
  simp [oscLieEquivDoubleExt]

@[simp]
lemma coordBar_oscLieEquivDoubleExt {n : ℕ} {lam : Fin n → ℝ}
    [IsQuadraticLieForm (OscBase.metric lam)] (hlam : ∀ i, lam i ≠ 0)
    (x : OscLieAlgebra n lam) :
    DoubleExt.coordBar (oscLieEquivDoubleExt hlam x) = x.coordNegOne := by
  cases x
  simp [oscLieEquivDoubleExt]

@[simp]
lemma symm_oscLieEquivDoubleExt {n : ℕ} {lam : Fin n → ℝ}
    [IsQuadraticLieForm (OscBase.metric lam)] (hlam : ∀ i, lam i ≠ 0)
    (z : DoubleExt (OscBase.metric lam) (OscBase.skewDeriv lam)) :
    (oscLieEquivDoubleExt hlam).symm z =
      ⟨DoubleExt.coordBar z, DoubleExt.coordE z, z.mid.fst, z.mid.snd⟩ := by
  rfl

/-- `oscLieEquivDoubleExt` is an isometry between `OscLieAlgebra.metric lam` and
`DoubleExt.metric (OscBase.metric lam) (OscBase.skewDeriv lam)`. -/
theorem oscLieEquivDoubleExt_metric {n : ℕ} {lam : Fin n → ℝ}
    [IsQuadraticLieForm (OscBase.metric lam)] (hlam : ∀ i, lam i ≠ 0)
    (x y : OscLieAlgebra n lam) :
    DoubleExt.metric (OscBase.metric lam) (OscBase.skewDeriv lam)
      (oscLieEquivDoubleExt hlam x) (oscLieEquivDoubleExt hlam y) =
      OscLieAlgebra.metric lam x y := by
  simp only [DoubleExt.metric_apply, OscBase.metric_apply, OscLieAlgebra.metric_apply,
    coordE_oscLieEquivDoubleExt, mid_oscLieEquivDoubleExt, coordBar_oscLieEquivDoubleExt]
  ring

/-- When all `λ_i ≠ 0`, `(OscLieAlgebra n lam, OscLieAlgebra.metric lam)` is a quadratic Lie
algebra. -/
abbrev isQuadraticLieFormOscMetric {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    IsQuadraticLieForm (OscLieAlgebra.metric lam) := by
  have _ := OscBase.isQuadraticLieFormMetric hlam
  let e := oscLieEquivDoubleExt hlam
  let M := DoubleExt.metric (OscBase.metric lam) (OscBase.skewDeriv lam)
  have hM : IsQuadraticLieForm M := inferInstance
  refine
    { isSymm := ⟨fun x y ↦ by
        rw [← oscLieEquivDoubleExt_metric hlam, ← oscLieEquivDoubleExt_metric hlam]
        exact hM.isSymm.eq (e x) (e y)⟩
      nondegenerate := by
        have hsep : (OscLieAlgebra.metric lam).SeparatingLeft := by
          intro x hx
          apply e.injective
          rw [map_zero]
          refine hM.separatingLeft (e x) fun z ↦ ?_
          have h := hx (e.symm z)
          rw [← oscLieEquivDoubleExt_metric hlam, e.apply_symm_apply] at h
          exact h
        exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
          rw [← oscLieEquivDoubleExt_metric hlam, hM.isSymm.eq (e y) (e x),
            oscLieEquivDoubleExt_metric hlam]
          exact hy x⟩
      lieInvariant x y z := by
        rw [← oscLieEquivDoubleExt_metric hlam, ← oscLieEquivDoubleExt_metric hlam,
          e.map_lie, e.map_lie]
        exact hM.lieInvariant (e x) (e y) (e z) }

/-- Let `(H, B_H)` be a real quadratic Lie algebra (in particular abelian), `0 < n`, and
`∀ i, 0 < lam i` (or more generally `lam i ≠ 0`). Every skew-symmetric derivation `D` of
`osc(λ) × H` satisfies `D (e_0, 0) = 0`. -/
theorem skewDerivation_osc_prod_eZero_eq_zero {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, lam i ≠ 0) {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (BH : LinearMap.BilinForm ℝ H) [IsQuadraticLieForm BH]
    (D : skewDerivations (prodQuadraticForm (OscLieAlgebra.metric lam) BH)) :
    D.1 (OscLieAlgebra.eZero, 0) = 0 := by
  have _ := OscBase.isQuadraticLieFormMetric hlam
  let e := oscLieEquivDoubleExt hlam
  let eProd : (OscLieAlgebra n lam × H) ≃ₗ⁅ℝ⁆
      (DoubleExt (OscBase.metric lam) (OscBase.skewDeriv lam) × H) :=
    { toFun p := (e p.1, p.2)
      map_add' p₁ p₂ := Prod.ext (e.map_add p₁.1 p₂.1) rfl
      map_smul' c p := Prod.ext (e.map_smul c p.1) rfl
      map_lie' := Prod.ext (e.map_lie _ _) rfl
      invFun q := (e.symm q.1, q.2)
      left_inv p := Prod.ext (e.symm_apply_apply p.1) rfl
      right_inv q := Prod.ext (e.apply_symm_apply q.1) rfl }
  let M_de := prodQuadraticForm
    (DoubleExt.metric (OscBase.metric lam) (OscBase.skewDeriv lam)) BH
  let D_de : skewDerivations M_de :=
    { val :=
        { toFun q := eProd (D.1 (eProd.symm q))
          map_add' q₁ q₂ := by simp
          map_smul' c q := by simp
          leibniz' q₁ q₂ := by
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hl := D.1.leibniz' (eProd.symm q₁) (eProd.symm q₂)
            change D.1 ⁅eProd.symm q₁, eProd.symm q₂⁆ =
              ⁅eProd.symm q₁, D.1 (eProd.symm q₂)⁆ - ⁅eProd.symm q₂, D.1 (eProd.symm q₁)⁆ at hl
            rw [eProd.symm.map_lie, hl, map_sub, eProd.map_lie, eProd.map_lie,
              eProd.apply_symm_apply, eProd.apply_symm_apply] }
      property := mem_skewDerivations_iff.mpr fun q₁ q₂ ↦ by
        have h := mem_skewDerivations_iff.mp D.2 (eProd.symm q₁) (eProd.symm q₂)
        have hm1 : M_de (eProd (D.1 (eProd.symm q₁))) q₂ =
            prodQuadraticForm (OscLieAlgebra.metric lam) BH (D.1 (eProd.symm q₁))
              (eProd.symm q₂) := by
          simp only [M_de, prodQuadraticForm_apply]
          have h1 := oscLieEquivDoubleExt_metric hlam (D.1 (eProd.symm q₁)).1 (eProd.symm q₂).1
          have h2 : oscLieEquivDoubleExt hlam (eProd.symm q₂).1 = q₂.1 := e.apply_symm_apply q₂.1
          change DoubleExt.metric _ _ (oscLieEquivDoubleExt hlam (D.1 (eProd.symm q₁)).1) q₂.1 +
            BH (D.1 (eProd.symm q₁)).2 q₂.2 =
            OscLieAlgebra.metric lam (D.1 (eProd.symm q₁)).1 (eProd.symm q₂).1 +
            BH (D.1 (eProd.symm q₁)).2 (eProd.symm q₂).2
          rw [← h2, h1]
          rfl
        have hm2 : M_de q₁ (eProd (D.1 (eProd.symm q₂))) =
            prodQuadraticForm (OscLieAlgebra.metric lam) BH (eProd.symm q₁)
              (D.1 (eProd.symm q₂)) := by
          simp only [M_de, prodQuadraticForm_apply]
          have h1 := oscLieEquivDoubleExt_metric hlam (eProd.symm q₁).1 (D.1 (eProd.symm q₂)).1
          have h2 : oscLieEquivDoubleExt hlam (eProd.symm q₁).1 = q₁.1 := e.apply_symm_apply q₁.1
          change DoubleExt.metric _ _ q₁.1 (oscLieEquivDoubleExt hlam (D.1 (eProd.symm q₂)).1) +
            BH q₁.2 (D.1 (eProd.symm q₂)).2 =
            OscLieAlgebra.metric lam (eProd.symm q₁).1 (D.1 (eProd.symm q₂)).1 +
            BH (eProd.symm q₁).2 (D.1 (eProd.symm q₂)).2
          rw [← h2, h1]
          rfl
        change M_de (eProd (D.1 (eProd.symm q₁))) q₂ +
          M_de q₁ (eProd (D.1 (eProd.symm q₂))) = 0
        rw [hm1, hm2]
        exact h }
  have h0 := skewDerivation_doubleExt_prod_eVec_eq_zero (OscBase.metric lam)
    (OscBase.skewDeriv lam) (OscBase.not_isNilpotent_skewDeriv hn hlam) BH D_de
  have heq : eProd.symm (DoubleExt.eVec, 0) = (OscLieAlgebra.eZero, 0) := by
    refine Prod.ext ?_ rfl
    change e.symm DoubleExt.eVec = OscLieAlgebra.eZero
    exact OscLieAlgebra.ext (by simp [e, OscLieAlgebra.eZero])
      (by simp [e, OscLieAlgebra.eZero])
      (by simp [e, OscLieAlgebra.eZero])
      (by simp [e, OscLieAlgebra.eZero])
  have h1 : eProd (D.1 (OscLieAlgebra.eZero, 0)) = 0 := by
    rw [← heq]
    exact h0
  exact eProd.injective (h1.trans (map_zero eProd).symm)

/-- There is no $k$-symplectic structure on `osc(λ) × H` for any `0 < n`, `∀ i, lam i ≠ 0`
(in particular `0 < lam i`), and any real quadratic Lie algebra `(H, B_H)` (in particular
abelian). -/
theorem isEmpty_kSymplecticStructure_osc_prod {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, lam i ≠ 0) {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (BH : LinearMap.BilinForm ℝ H) [IsQuadraticLieForm BH] (k : ℕ) :
    IsEmpty (KSymplecticStructure k (OscLieAlgebra n lam × H)) := by
  refine ⟨fun S ↦ ?_⟩
  have _ := isQuadraticLieFormOscMetric hlam
  let M := prodQuadraticForm (OscLieAlgebra.metric lam) BH
  let e0 : OscLieAlgebra n lam × H := (OscLieAlgebra.eZero, 0)
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg (fun p : OscLieAlgebra n lam × H ↦ p.1.coordZero) h
    exact one_ne_zero h1
  have hmem : e0 ∈ ⨅ α, LinearMap.ker (S.skewDerivation M α).1.toLinearMap := by
    rw [Submodule.mem_iInf]
    intro α
    rw [LinearMap.mem_ker]
    exact skewDerivation_osc_prod_eZero_eq_zero hn hlam BH (S.skewDerivation M α)
  rw [S.iInf_ker_skewDerivation_eq_bot M, Submodule.mem_bot] at hmem
  exact he0_ne hmem

/-- Single-factor consequence: for `0 < n` and `∀ i, lam i ≠ 0` (in particular `0 < lam i`), the
oscillator Lie algebra `osc(λ)` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_osc {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (OscLieAlgebra n lam)) := by
  have _ := OscBase.isQuadraticLieFormMetric hlam
  refine ⟨fun S ↦ ?_⟩
  exact (isEmpty_kSymplecticStructure_doubleExt (OscBase.metric lam) (OscBase.skewDeriv lam)
    (OscBase.not_isNilpotent_skewDeriv hn hlam) k).false (S.map (oscLieEquivDoubleExt hlam))

end Oscillator

/-! ### Explicit $n$-symplectic structure on $\mathfrak{sl}(n, \mathbb{R})$ for $n \ge 2$ -/

section SlnKSymplectic

/-- Explicit $n$-symplectic structure `(𝔥, θ₁, …, θₙ)` on `LieAlgebra.SpecialLinear.sl (Fin n) ℝ`
for every `n ≥ 2`, where `𝔥 = {A ∈ 𝔰𝔩(n, ℝ) | ∃ λ, A eₙ = λ eₙ}` and
`θ_α = (dE_{α, n}*)|_{𝔰𝔩(n, ℝ)}`. -/
def slnKSymplecticStructure (n : ℕ) (hn : 2 ≤ n) :
    KSymplecticStructure n (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let colLastInit : LieAlgebra.SpecialLinear.sl (Fin n) ℝ →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun A i := A.1 ⟨i.1, by have := i.isLt; omega⟩ last
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hcol_surj : Function.Surjective colLastInit := by
    intro c
    let M : Matrix (Fin n) (Fin n) ℝ := fun r s ↦
      if hr : r.1 < n - 1 then (if s = last then c ⟨r.1, hr⟩ else 0) else 0
    have htr : M ∈ LieAlgebra.SpecialLinear.sl (Fin n) ℝ := by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      change M r r = 0
      dsimp only [M]
      split_ifs with hr hrs
      · exfalso
        have : r.1 = n - 1 := congrArg Fin.val hrs
        omega
      · rfl
      · rfl
    refine ⟨⟨M, htr⟩, funext fun i ↦ ?_⟩
    change M ⟨i.1, _⟩ last = c i
    dsimp only [M]
    simp [i.isLt]
  let hSub : Submodule ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) := LinearMap.ker colLastInit
  have hmem_iff : ∀ A : LieAlgebra.SpecialLinear.sl (Fin n) ℝ,
      A ∈ hSub ↔ ∀ i : Fin n, i ≠ last → A.1 i last = 0 := by
    intro A
    rw [LinearMap.mem_ker]
    constructor
    · intro h i hi
      have hlt : i.1 < n - 1 := by
        have hne : i.1 ≠ n - 1 := fun heq ↦ hi (Fin.ext heq)
        have := i.isLt
        omega
      exact congrFun h ⟨i.1, hlt⟩
    · intro h
      funext i
      have hi_lt := i.isLt
      exact h ⟨i.1, by omega⟩ (fun heq ↦ by
        have : i.1 = n - 1 := congrArg Fin.val heq
        omega)
  have hmul_last : ∀ A B : LieAlgebra.SpecialLinear.sl (Fin n) ℝ,
      A ∈ hSub → B ∈ hSub → ∀ α : Fin n, (A.1 * B.1 - B.1 * A.1) α last = 0 := by
    intro A B hA hB α
    have hA' := (hmem_iff A).mp hA
    have hB' := (hmem_iff B).mp hB
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hs1 : ∑ j : Fin n, A.1 α j * B.1 j last = A.1 α last * B.1 last last := by
      rw [Finset.sum_eq_single last]
      · intro j _ hj; rw [hB' j hj, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ last))
    have hs2 : ∑ j : Fin n, B.1 α j * A.1 j last = B.1 α last * A.1 last last := by
      rw [Finset.sum_eq_single last]
      · intro j _ hj; rw [hA' j hj, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ last))
    rw [hs1, hs2]
    by_cases hα : α = last
    · subst hα; ring
    · rw [hA' α hα, hB' α hα, zero_mul, zero_mul, sub_self]
  let hLie : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :=
    { hSub with
      lie_mem' {A B} hA hB := by
        change ⁅A, B⁆ ∈ hSub
        rw [hmem_iff]
        intro α _
        rw [LieAlgebra.SpecialLinear.sl_bracket]
        exact hmul_last A B hA hB α }
  let E_coord : Fin n → Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) := fun α ↦
    { toFun A := A.1 α last
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hdim_sl : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = (n - 1) * (n + 1) := by
    rw [TauCeti.finrank_sl, Fintype.card_fin]
    zify [show 1 ≤ n ^ 2 by nlinarith, show 1 ≤ n by omega]
    ring
  have hdim_h : Module.finrank ℝ hLie = (n - 1) * n := by
    change Module.finrank ℝ hSub = (n - 1) * n
    have hrn := LinearMap.finrank_range_add_finrank_ker colLastInit
    rw [LinearMap.range_eq_top.mpr hcol_surj, finrank_top, Module.finrank_fin_fun, hdim_sl] at hrn
    have hexp : (n - 1) * (n + 1) = (n - 1) * n + (n - 1) := Nat.mul_succ (n - 1) n
    linarith
  refine
    { rankFactor := n - 1
      hk := by omega
      hrankFactor := by omega
      finrank_eq := hdim_sl
      subalg := hLie
      finrank_subalg := hdim_h
      forms := fun α ↦ exactBilinForm (E_coord α)
      isCocycle := fun α ↦ isLieTwoCocycle_exactBilinForm (E_coord α)
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro X hX
        rw [Submodule.mem_iInf] at hX
        have hbr_zero : ∀ (α : Fin n) (Y : LieAlgebra.SpecialLinear.sl (Fin n) ℝ),
            (X.1 * Y.1 - Y.1 * X.1) α last = 0 := by
          intro α Y
          have h := LinearMap.congr_fun (LinearMap.mem_ker.mp (hX α)) Y
          have h' : E_coord α ⁅X, Y⁆ = 0 := neg_eq_zero.mp (by simpa using h)
          change (⁅X, Y⁆).1 α last = 0 at h'
          rwa [LieAlgebra.SpecialLinear.sl_bracket] at h'
        have hoff_nonlast : ∀ i : Fin n, i ≠ last → ∀ α : Fin n,
            (X.1 α i - (if α = i then X.1 last last else 0)) = 0 := by
          intro i hi α
          let Y_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.single i last 1
          have hY_tr : Y_mat ∈ LieAlgebra.SpecialLinear.sl (Fin n) ℝ := by
            rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            change Matrix.single i last (1 : ℝ) r r = 0
            rw [Matrix.single_apply]
            split_ifs with h1
            · exact False.elim (hi (h1.1.trans h1.2.symm))
            · rfl
          have h0 := hbr_zero α ⟨Y_mat, hY_tr⟩
          change (X.1 * Y_mat) α last - (Y_mat * X.1) α last = 0 at h0
          have hm1 : (X.1 * Y_mat) α last = X.1 α i := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · dsimp only [Y_mat]
              rw [Matrix.single_apply]
              split_ifs with h1
              · exact mul_one _
              · exact False.elim (h1 ⟨rfl, rfl⟩)
            · intro j _ hj
              dsimp only [Y_mat]
              rw [Matrix.single_apply]
              split_ifs with h1
              · exact False.elim (hj h1.1.symm)
              · exact mul_zero _
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
          have hm2 : (Y_mat * X.1) α last = if α = i then X.1 last last else 0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single last]
            · dsimp only [Y_mat]
              rw [Matrix.single_apply]
              split_ifs with h1 h2 h2
              · exact one_mul _
              · exact False.elim (h2 h1.1.symm)
              · exact False.elim (h1 ⟨h2.symm, rfl⟩)
              · exact zero_mul _
            · intro j _ hj
              dsimp only [Y_mat]
              rw [Matrix.single_apply]
              split_ifs with h1
              · exact False.elim (hj h1.2.symm)
              · exact zero_mul _
            · intro hnot; exact False.elim (hnot (Finset.mem_univ last))
          rwa [hm1, hm2] at h0
        have hcol_last : ∀ α : Fin n, α ≠ last → X.1 α last = 0 := by
          intro α hα
          let D_mat : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.single α α 1 - Matrix.single last last 1
          have hD_tr : D_mat ∈ LieAlgebra.SpecialLinear.sl (Fin n) ℝ := by
            rw [LieAlgebra.SpecialLinear.mem_sl_iff]
            simp [D_mat, Matrix.trace_sub]
          have h0 := hbr_zero α ⟨D_mat, hD_tr⟩
          change (X.1 * D_mat) α last - (D_mat * X.1) α last = 0 at h0
          have hm1 : (X.1 * D_mat) α last = -(X.1 α last) := by
            rw [Matrix.mul_apply, Finset.sum_eq_single last]
            · dsimp only [D_mat]
              rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
              split_ifs with h1 h2 h2
              · exact False.elim (hα h1.1)
              · exact False.elim (hα h1.1)
              · ring
              · exact False.elim (h2 ⟨rfl, rfl⟩)
            · intro j _ hj
              dsimp only [D_mat]
              rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
              split_ifs with h1 h2 h2
              · exact False.elim (hα h1.2)
              · exact False.elim (hα h1.2)
              · exact False.elim (hj h2.1.symm)
              · ring
            · intro hnot; exact False.elim (hnot (Finset.mem_univ last))
          have hm2 : (D_mat * X.1) α last = X.1 α last := by
            rw [Matrix.mul_apply, Finset.sum_eq_single α]
            · dsimp only [D_mat]
              rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
              split_ifs with h1 h2 h2
              · exact False.elim (hα h2.1.symm)
              · ring
              · exact False.elim (h1 ⟨rfl, rfl⟩)
              · exact False.elim (h1 ⟨rfl, rfl⟩)
            · intro j _ hj
              dsimp only [D_mat]
              rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
              split_ifs with h1 h2 h2
              · exact False.elim (hj h1.2.symm)
              · exact False.elim (hj h1.2.symm)
              · exact False.elim (hα h2.1.symm)
              · ring
            · intro hnot; exact False.elim (hnot (Finset.mem_univ α))
          rw [hm1, hm2] at h0
          linarith
        have hentry : ∀ r s : Fin n, X.1 r s = if r = s then X.1 last last else 0 := by
          intro r s
          by_cases hs : s = last
          · subst hs
            by_cases hr : r = last
            · subst hr; simp
            · simp [hr, hcol_last r hr]
          · exact sub_eq_zero.mp (hoff_nonlast s hs r)
        have hX_last : X.1 last last = 0 := by
          have htr : Matrix.trace X.1 = 0 := LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2
          rw [Matrix.trace, Finset.sum_congr rfl (fun r _ ↦ by
            change X.1 r r = X.1 last last
            simpa using hentry r r), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at htr
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact (mul_eq_zero.mp htr).resolve_left hn_ne
        apply Subtype.ext
        ext r s
        rw [hentry r s, hX_last, ite_self, ZeroMemClass.coe_zero, Matrix.zero_apply]
      isotropic := fun α {A B} hA hB ↦ by
        rw [exactBilinForm_apply]
        change -((⁅A, B⁆).1 α last) = 0
        rw [LieAlgebra.SpecialLinear.sl_bracket, hmul_last A B hA hB α, neg_zero] }

/-- Characterization of the isotropic subalgebra of `slnKSymplecticStructure n hn` in terms of the
last basis vector `eₙ = Pi.single ⟨n - 1, _⟩ 1`: `A ∈ subalg ↔ ∃ λ : ℝ, A *ᵥ eₙ = λ • eₙ`. -/
theorem mem_slnKSymplecticStructure_subalg_iff {n : ℕ} (hn : 2 ≤ n)
    (A : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    A ∈ (slnKSymplecticStructure n hn).subalg ↔
      ∃ lam : ℝ, A.1 *ᵥ Pi.single ⟨n - 1, by omega⟩ (1 : ℝ) =
        lam • Pi.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  change (fun i : Fin (n - 1) ↦ A.1 ⟨i.1, by have := i.isLt; omega⟩ last) = 0 ↔
    ∃ lam : ℝ, A.1 *ᵥ Pi.single last (1 : ℝ) = lam • Pi.single last (1 : ℝ)
  have hmul_vec : ∀ i : Fin n, (A.1 *ᵥ Pi.single last (1 : ℝ)) i = A.1 i last := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  constructor
  · intro h0
    refine ⟨A.1 last last, funext fun i ↦ ?_⟩
    rw [hmul_vec i, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = last
    · subst hi; simp
    · have hlt : i.1 < n - 1 := by
        have hne : i.1 ≠ n - 1 := fun heq ↦ hi (Fin.ext heq)
        have := i.isLt
        omega
      have hi0 : A.1 i last = 0 := congrFun h0 ⟨i.1, hlt⟩
      simp [hi0, Pi.single_eq_of_ne hi]
  · rintro ⟨lam, hlam⟩
    funext i
    have hi_lt := i.isLt
    have hi := congrFun hlam ⟨i.1, by omega⟩
    rw [hmul_vec] at hi
    have hne : (⟨i.1, by omega⟩ : Fin n) ≠ last := fun heq ↦ by
      have : i.1 = n - 1 := congrArg Fin.val heq
      omega
    simpa [Pi.single_eq_of_ne hne] using hi

/-- For `n < 2`, `𝔰𝔩(n, ℝ)` is zero-dimensional and therefore admits no $k$-symplectic structure
for any `k`, showing that the boundary condition `2 ≤ n` in `slnKSymplecticStructure` is sharp
(`main.tex:548-550`). -/
theorem isEmpty_kSymplecticStructure_sl_of_lt_two {n : ℕ} (hn : n < 2) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgebra.SpecialLinear.sl (Fin n) ℝ)) := by
  refine ⟨fun S ↦ ?_⟩
  have hdim : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = 0 := by
    rw [TauCeti.finrank_sl, Fintype.card_fin]
    interval_cases n <;> norm_num
  have hpos : 0 < S.rankFactor * (k + 1) := Nat.mul_pos S.hrankFactor (Nat.succ_pos k)
  have heq := S.finrank_eq
  omega

end SlnKSymplectic

end Papers.arxiv_2302_09660

end
