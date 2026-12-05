module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.Duality
public import Papers.arxiv_2303_15073.PolyhedralDecomp
public import Papers.arxiv_2303_15073.MatrixAndVertices

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Parametric RLT Convex Underestimator, Frank–Wolfe Attainment, and Exactness Conditions

Formalizes Section 5 of `arXiv:2303.15073`: the parametric RLT fiber
$\mathcal{F}(\hat x)$, the convex underestimator
$\ell_R(\hat x) = c^\top \hat x + \ell_R^0(\hat x)$, parametric dual `(RLT-D)(\hat x)` and strong
duality on fibers, uniform unboundedness when $\ell_R(\hat x_0) = -\infty$ (Lemma 5.1),
piecewise-linear convexity via Minkowski–Weyl on the dual polyhedron (Lemma 5.2), Frank–Wolfe
quadratic attainment (`exists_isMinOn_qpObj_of_bddBelow`), and the minimal-face exactness
characterization for `(RLT)` (Proposition 5.1).

## Main declarations

- `rltFiber`, `rltUnderestimator0`, `rltUnderestimator`, `rltUnderestimator_le_qpObj`,
  `rltOptVal_eq_iInf_rltUnderestimator`: fiber, underestimator, and projection infimum
  (`\eqref{param_feas_region}`–`\eqref{conv_underest_3}`).
- `IsRLTFiberDualFeasible`, `rltFiberDualObj`, `rltFiberDualOptVal`,
  `rltUnderestimator0_eq_rltFiberDualOptVal`: parametric dual `(RLT-D)(x)` and strong duality.
- `rltUnderestimator_eq_bot_of_exists_eq_bot`: uniform unboundedness on $F$ (Lemma 5.1).
- `exists_finset_rltUnderestimator_eq_iInf_affine`, `convexOn_rltUnderestimator`: finite polyhedral
  envelope and convexity of $\ell_R$ on $F$ (Lemma 5.2).
- `exists_isMinOn_qpObj_of_bddBelow`: Frank–Wolfe quadratic attainment on nonempty polyhedra.
- `rltOptVal_eq_qpOptVal_iff_exists_minimalFace_isMinOn`: minimal-face exactness condition
  (Proposition 5.1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix
/-! ### Private algebraic and Farkas helpers -/
section PrivateHelpers
private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (u : m → ℝ) (x : n → ℝ) : (A *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (Aᵀ *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sumElim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u₁ : α → ℝ) (u₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
private lemma qpObj_add_smul {n : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (c x d : n → ℝ) (t : ℝ) :
    qpObj Q c (x + t • d) =
      qpObj Q c x + t * (d ⬝ᵥ (Q.toMatrix *ᵥ x + c)) +
        (1 / 2 : ℝ) * t ^ 2 * (d ⬝ᵥ (Q.toMatrix *ᵥ d)) := by
  have hsym : x ⬝ᵥ (Q.toMatrix *ᵥ d) = d ⬝ᵥ (Q.toMatrix *ᵥ x) := by
    rw [dotProduct_comm x, mulVec_dotProduct_eq, Q.transpose_toMatrix]
  have hcd : c ⬝ᵥ d = d ⬝ᵥ c := dotProduct_comm c d
  simp only [qpObj_def, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hcd]
  ring

private lemma quad_nonneg_of_forall_add_smul_bddBelow {n : Type*} [Fintype n]
    {Q : Matrix.SymmFrobenius n} {c x d : n → ℝ} {M : ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → M ≤ qpObj Q c (x + t • d)) :
    0 ≤ d ⬝ᵥ (Q.toMatrix *ᵥ d) ∧
      (d ⬝ᵥ (Q.toMatrix *ᵥ d) = 0 → 0 ≤ d ⬝ᵥ (Q.toMatrix *ᵥ x + c)) := by
  set a : ℝ := (1 / 2 : ℝ) * (d ⬝ᵥ (Q.toMatrix *ᵥ d))
  set b : ℝ := d ⬝ᵥ (Q.toMatrix *ᵥ x + c)
  have hquad (t : ℝ) (ht : 0 ≤ t) : M ≤ qpObj Q c x + b * t + a * t ^ 2 := by
    have h := hbdd t ht; rw [qpObj_add_smul] at h; dsimp only [a, b]; linarith
  have ha_nn : 0 ≤ a := by
    by_contra hlt; push Not at hlt
    let t : ℝ := max 1 ((|b| + |qpObj Q c x - M| + 1) / (-a))
    have ht1 : 1 ≤ t := le_max_left 1 _
    have hmul : |b| + |qpObj Q c x - M| + 1 ≤ (-a) * t := by
      have h1 : (|b| + |qpObj Q c x - M| + 1) / (-a) ≤ t := le_max_right 1 _
      have h2 := (div_le_iff₀ (neg_pos.mpr hlt)).mp h1
      nlinarith
    have hmul_t : (|b| + |qpObj Q c x - M| + 1) * t ≤ (-a * t) * t :=
      mul_le_mul_of_nonneg_right hmul (by linarith)
    have ha_sq : a * t ^ 2 ≤ -(|b| * t + |qpObj Q c x - M| * t + t) := by nlinarith
    have hb_le : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
    have hM_le : |qpObj Q c x - M| ≤ |qpObj Q c x - M| * t := by
      nlinarith [abs_nonneg (qpObj Q c x - M)]
    have hq := hquad t (by linarith)
    have habs := le_abs_self (qpObj Q c x - M)
    linarith
  refine ⟨by dsimp only [a] at ha_nn; linarith, fun hd0 ↦ ?_⟩
  have ha0 : a = 0 := by dsimp only [a]; rw [hd0, mul_zero]
  by_contra hblt; push Not at hblt
  let t : ℝ := max 0 ((qpObj Q c x - M + 1) / (-b))
  have hmul : qpObj Q c x - M + 1 ≤ (-b) * t := by
    have h1 : (qpObj Q c x - M + 1) / (-b) ≤ t := le_max_right 0 _
    have h2 := (div_le_iff₀ (neg_pos.mpr hblt)).mp h1
    nlinarith
  have hq := hquad t (le_max_left 0 _)
  rw [ha0, zero_mul, add_zero] at hq
  nlinarith

private def fiberFarkasA {n m p : Type*} [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    Matrix (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n))) (n × n) ℝ :=
  Matrix.fromRows
    (Matrix.fromRows
      (Matrix.of fun (kb : p × n) (ab : n × n) ↦ if ab.2 = kb.2 then H ab.1 kb.1 else 0)
      (Matrix.of fun (kb : p × n) (ab : n × n) ↦ if ab.2 = kb.2 then -H ab.1 kb.1 else 0))
    (Matrix.fromRows (Matrix.of fun (ij : m × m) (ab : n × n) ↦ -(G ab.1 ij.1 * G ab.2 ij.2))
      (Matrix.of fun (a₀b₀ : n × n) (ab : n × n) ↦
        (if ab = a₀b₀ then (1 : ℝ) else 0) - (if ab = (a₀b₀.2, a₀b₀.1) then 1 else 0)))

private def fiberFarkasRhs {n m p : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ) (x : n → ℝ) :
    ((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n)) → ℝ :=
  Sum.elim
    (Sum.elim (fun kb : p × n ↦ h kb.1 * x kb.2) (fun kb : p × n ↦ -(h kb.1 * x kb.2)))
    (Sum.elim
      (fun ij : m × m ↦ g ij.1 * g ij.2 - (Gᵀ *ᵥ x) ij.1 * g ij.2 - g ij.1 * (Gᵀ *ᵥ x) ij.2)
      (0 : n × n → ℝ))

private noncomputable def fiberFarkasObj {n : Type*} (Q : Matrix.SymmFrobenius n) :
    (n × n) → ℝ :=
  fun ab ↦ -((1 / 2 : ℝ) * Q.toMatrix ab.1 ab.2)

private lemma fiberFarkasA_pos {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (kb : p × n) :
    (fiberFarkasA G H *ᵥ Y) (Sum.inl (Sum.inl kb)) = ∑ a : n, H a kb.1 * Y (a, kb.2) := by
  simp [fiberFarkasA, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private lemma fiberFarkasA_neg {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (kb : p × n) :
    (fiberFarkasA G H *ᵥ Y) (Sum.inl (Sum.inr kb)) = -(∑ a : n, H a kb.1 * Y (a, kb.2)) := by
  simp [fiberFarkasA, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_neg_distrib]

private lemma fiberFarkasA_quad {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (ij : m × m) :
    (fiberFarkasA G H *ᵥ Y) (Sum.inr (Sum.inl ij)) =
      -(∑ a : n, ∑ b : n, G a ij.1 * G b ij.2 * Y (a, b)) := by
  simp [fiberFarkasA, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_neg_distrib]

private lemma fiberFarkasA_symm {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (ab : n × n) :
    (fiberFarkasA G H *ᵥ Y) (Sum.inr (Sum.inr ab)) = Y ab - Y (ab.2, ab.1) := by
  have h1 : (fiberFarkasA G H *ᵥ Y) (Sum.inr (Sum.inr ab)) = ∑ xy : n × n,
      ((if xy = ab then (1 : ℝ) else 0) - (if xy = (ab.2, ab.1) then 1 else 0)) * Y xy := by
    simp [fiberFarkasA, Matrix.mulVec, dotProduct]
  rw [h1]; simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma fiberFarkas_dual_Q {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] {Q : Matrix.SymmFrobenius n} {G : Matrix n m ℝ} {H : Matrix n p ℝ}
    {ξ : ((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n)) → ℝ}
    (hAξ : (fiberFarkasA G H)ᵀ *ᵥ ξ = fiberFarkasObj Q) :
    let R : Matrix p n ℝ := Matrix.of fun k b ↦
      ξ (Sum.inl (Sum.inr (k, b))) - ξ (Sum.inl (Sum.inl (k, b)))
    let Smat : Matrix m m ℝ := Matrix.of fun i j ↦
      ξ (Sum.inr (Sum.inl (i, j))) + ξ (Sum.inr (Sum.inl (j, i)));
    Rᵀ * Hᵀ + H * R + G * Smat * Gᵀ = Q.toMatrix := by
  intro R Smat; ext a b
  let R₁ : p × n → ℝ := fun kb ↦ ξ (Sum.inl (Sum.inl kb))
  let R₂ : p × n → ℝ := fun kb ↦ ξ (Sum.inl (Sum.inr kb))
  let ξ₄ : m × m → ℝ := fun ij ↦ ξ (Sum.inr (Sum.inl ij))
  let ξ₅ : n × n → ℝ := fun ab ↦ ξ (Sum.inr (Sum.inr ab))
  have hξ_sub : ξ = Sum.elim (Sum.elim R₁ R₂) (Sum.elim ξ₄ ξ₅) := by
    ext ((kb | kb) | (ij | ab)) <;> rfl
  have hentry (x y : n) :
      -(∑ k : p, H x k * R k y) - (∑ i : m, ∑ j : m, ξ₄ (i, j) * (G x i * G y j)) +
        (ξ₅ (x, y) - ξ₅ (y, x)) = -((1 / 2 : ℝ) * Q.toMatrix x y) := by
    let exy : n × n → ℝ := Pi.single (x, y) 1
    have hpair : fiberFarkasObj Q ⬝ᵥ exy = -((1 / 2 : ℝ) * Q.toMatrix x y) := by
      unfold fiberFarkasObj; simp [exy]
    rw [← hAξ, mulVec_dotProduct_eq, Matrix.transpose_transpose] at hpair
    let vB := fiberFarkasA G H *ᵥ exy
    have hvB : vB = Sum.elim (Sum.elim (vB ∘ Sum.inl ∘ Sum.inl) (vB ∘ Sum.inl ∘ Sum.inr))
        (Sum.elim (vB ∘ Sum.inr ∘ Sum.inl) (vB ∘ Sum.inr ∘ Sum.inr)) := by
      ext ((kb | kb) | (ij | ab)) <;> rfl
    change ξ ⬝ᵥ vB = _ at hpair
    rw [hξ_sub, hvB, sumElim_dotProduct, sumElim_dotProduct, sumElim_dotProduct] at hpair
    have hR_xy : R₁ ⬝ᵥ (vB ∘ Sum.inl ∘ Sum.inl) + R₂ ⬝ᵥ (vB ∘ Sum.inl ∘ Sum.inr) =
        -(∑ k : p, H x k * R k y) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
      have hstep (k : p) (b₀ : n) :
          R₁ (k, b₀) * (vB ∘ Sum.inl ∘ Sum.inl) (k, b₀) +
            R₂ (k, b₀) * (vB ∘ Sum.inl ∘ Sum.inr) (k, b₀) =
            if b₀ = y then -(H x k * R k y) else 0 := by
        change R₁ (k, b₀) * (fiberFarkasA G H *ᵥ exy) (Sum.inl (Sum.inl (k, b₀))) +
          R₂ (k, b₀) * (fiberFarkasA G H *ᵥ exy) (Sum.inl (Sum.inr (k, b₀))) = _
        rw [fiberFarkasA_pos, fiberFarkasA_neg]
        by_cases hby : b₀ = y
        · subst hby
          have hsum_s : (∑ a₀ : n, H a₀ k * exy (a₀, b₀)) = H x k := by
            rw [Finset.sum_eq_single x]
            · simp [exy]
            · intro a₀ _ ha₀; simp [exy, Pi.single_eq_of_ne (fun heq ↦ ha₀ (Prod.mk.inj heq).1)]
            · intro hm; exact False.elim (hm (Finset.mem_univ x))
          rw [hsum_s]; simp only [↓reduceIte, R, Matrix.of_apply, R₁, R₂]; ring
        · have hsum_z : (∑ a₀ : n, H a₀ k * exy (a₀, b₀)) = 0 := Finset.sum_eq_zero fun a₀ _ ↦ by
            simp [exy, Pi.single_eq_of_ne (fun heq ↦ hby (Prod.mk.inj heq).2)]
          rw [hsum_z]; simp [hby]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
    have hQ_xy : ξ₄ ⬝ᵥ (vB ∘ Sum.inr ∘ Sum.inl) =
        -(∑ i : m, ∑ j : m, ξ₄ (i, j) * (G x i * G y j)) := by
      simp only [dotProduct, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change ξ₄ (i, j) * (fiberFarkasA G H *ᵥ exy) (Sum.inr (Sum.inl (i, j))) = _
      rw [fiberFarkasA_quad]
      have hinner : (∑ a₀ : n, ∑ b₀ : n, G a₀ i * G b₀ j * exy (a₀, b₀)) = G x i * G y j := by
        rw [← Fintype.sum_prod_type', Finset.sum_eq_single (x, y)]
        · simp [exy]
        · intro ab _ hab; simp [exy, Pi.single_eq_of_ne hab]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hinner]; ring
    have hS_xy : ξ₅ ⬝ᵥ (vB ∘ Sum.inr ∘ Sum.inr) = ξ₅ (x, y) - ξ₅ (y, x) := by
      have hval : (vB ∘ Sum.inr ∘ Sum.inr) = exy - fun ab : n × n ↦ exy (ab.2, ab.1) := by
        ext ab; exact fiberFarkasA_symm G H exy ab
      rw [hval, dotProduct_sub]
      have h1 : ξ₅ ⬝ᵥ exy = ξ₅ (x, y) := by simp [exy]
      have h2 : (ξ₅ ⬝ᵥ fun ab : n × n ↦ exy (ab.2, ab.1)) = ξ₅ (y, x) := by
        simp only [dotProduct]; rw [Finset.sum_eq_single (y, x)]
        · simp [exy]
        · intro ab _ hab; simp [exy, Pi.single_eq_of_ne (fun heq ↦
            hab (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1))]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [h1, h2]
    linarith [hpair, hR_xy, hQ_xy, hS_xy]
  have hab := hentry a b; have hba := hentry b a; rw [Q.toMatrix_apply_comm b a] at hba
  have hGSG_ab : (G * Smat * Gᵀ) a b =
      (∑ i : m, ∑ j : m, ξ₄ (i, j) * (G a i * G b j)) +
        (∑ i : m, ∑ j : m, ξ₄ (i, j) * (G b i * G a j)) := by
    have h1 : (G * Smat * Gᵀ) a b = ∑ i : m, ∑ j : m, G a i * Smat i j * G b j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [h1]; simp only [Smat, Matrix.of_apply, ξ₄, mul_add, add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hRH_ab : (Rᵀ * Hᵀ + H * R) a b =
      (∑ k : p, H b k * R k a) + (∑ k : p, H a k * R k b) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _) rfl
  simp only [Matrix.add_apply] at hRH_ab ⊢; linarith

end PrivateHelpers

/-! ### Parametric RLT fiber and convex underestimator -/

section FiberAndUnderestimator
variable {n m p : Type*} [Fintype n]

/-- Parametric RLT fiber $\mathcal{F}(x) = \{X \in \mathbb{S}^n : (x, X) \in \mathcal{F}\}$ over a
vector `x : n → ℝ`. -/
def rltFiber (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    Set (Matrix.SymmFrobenius n) := {X | (x, X) ∈ rltFeasible G g H h}
lemma rltFiber_def (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltFiber G g H h x = {X | (x, X) ∈ rltFeasible G g H h} := rfl
@[simp, grind =] lemma mem_rltFiber_iff {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ}
    {h : p → ℝ} {x : n → ℝ} {X : Matrix.SymmFrobenius n} :
    X ∈ rltFiber G g H h x ↔ (x, X) ∈ rltFeasible G g H h := Iff.rfl
/-- For `x ∈ qpFeasible G g H h`, `symmOuter x` belongs to `rltFiber G g H h x`. -/
theorem symmOuter_mem_rltFiber {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) : symmOuter x ∈ rltFiber G g H h x :=
  symmOuter_mem_rltFeasible hx
/-- `rltFiber G g H h x` is nonempty if and only if `x ∈ qpFeasible G g H h`. -/
theorem nonempty_rltFiber_iff {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} : (rltFiber G g H h x).Nonempty ↔ x ∈ qpFeasible G g H h :=
  ⟨fun ⟨_, hX⟩ ↦ fst_mem_qpFeasible_of_mem_rltFeasible hX,
    fun hx ↦ ⟨symmOuter x, symmOuter_mem_rltFiber hx⟩⟩
/-- Homogeneous parametric RLT underestimator
$\ell_R^0(x) = \inf \{\frac{1}{2}\langle Q, X \rangle : X \in \mathcal{F}(x)\}$. -/
noncomputable def rltUnderestimator0 (Q : Matrix.SymmFrobenius n)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) : EReal :=
  sInf ((fun X : Matrix.SymmFrobenius n ↦ ((1 / 2 : ℝ) * inner ℝ Q X : EReal)) ''
    rltFiber G g H h x)
lemma rltUnderestimator0_def (Q : Matrix.SymmFrobenius n)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltUnderestimator0 Q G g H h x =
      sInf ((fun X : Matrix.SymmFrobenius n ↦ ((1 / 2 : ℝ) * inner ℝ Q X : EReal)) ''
        rltFiber G g H h x) := rfl
lemma rltUnderestimator0_le_inner_of_mem {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hX : X ∈ rltFiber G g H h x) :
    rltUnderestimator0 Q G g H h x ≤ ((1 / 2 : ℝ) * inner ℝ Q X : EReal) :=
  sInf_le ⟨X, hX, rfl⟩
lemma le_rltUnderestimator0_iff {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {x : n → ℝ} {r : ℝ} :
    (r : EReal) ≤ rltUnderestimator0 Q G g H h x ↔
      ∀ X ∈ rltFiber G g H h x, r ≤ (1 / 2 : ℝ) * inner ℝ Q X := by
  simp only [rltUnderestimator0_def, le_sInf_iff, Set.forall_mem_image]
  exact ⟨fun h X hX ↦ EReal.coe_le_coe_iff.mp (h hX),
    fun h X hX ↦ EReal.coe_le_coe_iff.mpr (h X hX)⟩
lemma rltUnderestimator0_eq_bot_iff {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {x : n → ℝ} :
    rltUnderestimator0 Q G g H h x = ⊥ ↔
      ∀ M : ℝ, ∃ X ∈ rltFiber G g H h x, (1 / 2 : ℝ) * inner ℝ Q X < M := by
  rw [rltUnderestimator0_def]
  constructor
  · intro hbot M
    obtain ⟨_, ⟨X, hX, rfl⟩, hlt⟩ := sInf_lt_iff.mp (hbot ▸ EReal.bot_lt_coe M)
    exact ⟨X, hX, EReal.coe_lt_coe_iff.mp hlt⟩
  · intro hall
    refine (EReal.eq_bot_iff_forall_lt _).mpr fun M ↦ ?_
    obtain ⟨X, hX, hlt⟩ := hall M
    exact (rltUnderestimator0_le_inner_of_mem hX).trans_lt (EReal.coe_lt_coe_iff.mpr hlt)
/-- Convex underestimator $\ell_R(x) = c^\top x + \ell_R^0(x)$ induced by `(RLT)`. -/
noncomputable def rltUnderestimator (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) : EReal :=
  ((c ⬝ᵥ x : ℝ) : EReal) + rltUnderestimator0 Q G g H h x
lemma rltUnderestimator_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltUnderestimator Q c G g H h x =
      ((c ⬝ᵥ x : ℝ) : EReal) + rltUnderestimator0 Q G g H h x := rfl

/-- Fiber infimum characterization $\ell_R(x) = \inf_{X \in \mathcal{F}(x)}
(\frac{1}{2}\langle Q, X \rangle + c^\top x)$. -/
theorem rltUnderestimator_eq_sInf_rltFiber (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltUnderestimator Q c G g H h x =
      sInf ((fun X : Matrix.SymmFrobenius n ↦ (rltObj Q c (x, X) : EReal)) ''
        rltFiber G g H h x) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨X, hX, rfl⟩
    dsimp only; rw [rltUnderestimator_def, rltObj_def, add_comm, EReal.coe_add]
    exact add_le_add_left (rltUnderestimator0_le_inner_of_mem hX) _
  · cases h0 : rltUnderestimator0 Q G g H h x with
    | bot =>
      rw [rltUnderestimator_def, h0, EReal.add_bot]
      refine le_of_eq ((EReal.eq_bot_iff_forall_lt _).mpr fun M ↦ ?_)
      obtain ⟨X, hX, hlt⟩ := rltUnderestimator0_eq_bot_iff.mp h0 (M - c ⬝ᵥ x)
      have hmem : ((rltObj Q c (x, X) : ℝ) : EReal) ∈
          (fun Y : Matrix.SymmFrobenius n ↦ (rltObj Q c (x, Y) : EReal)) ''
            rltFiber G g H h x := ⟨X, hX, rfl⟩
      exact (sInf_le hmem).trans_lt (by rw [rltObj_def, EReal.coe_lt_coe_iff]; linarith)
    | coe r =>
      rw [rltUnderestimator_def, h0, ← EReal.coe_add]
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      cases z with
      | bot => exact (not_lt_of_ge bot_le hz).elim
      | top => exact le_top
      | coe y =>
        have hry : (r : EReal) < ((y - c ⬝ᵥ x : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff] at hz ⊢; linarith
        rw [← h0, rltUnderestimator0_def] at hry
        obtain ⟨_, ⟨X, hX, rfl⟩, hlt⟩ := sInf_lt_iff.mp hry
        dsimp only at hlt; rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
        have hmem : ((rltObj Q c (x, X) : ℝ) : EReal) ∈
            (fun Y : Matrix.SymmFrobenius n ↦ (rltObj Q c (x, Y) : EReal)) ''
              rltFiber G g H h x := ⟨X, hX, rfl⟩
        exact (sInf_le hmem).trans
          (EReal.coe_le_coe_iff.mpr (by rw [rltObj_def]; linarith))
    | top =>
      have hemp : rltFiber G g H h x = ∅ := by
        by_contra hne
        obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty.mpr hne
        exact (EReal.coe_lt_top _).not_ge (h0 ▸ rltUnderestimator0_le_inner_of_mem hX)
      rw [rltUnderestimator_def, h0, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), hemp,
        Set.image_empty, sInf_empty]

/-- `rltUnderestimator` underestimates `qpObj` at every feasible point `x ∈ qpFeasible G g H h`. -/
theorem rltUnderestimator_le_qpObj {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    rltUnderestimator Q c G g H h x ≤ (qpObj Q c x : EReal) := by
  rw [rltUnderestimator_eq_sInf_rltFiber, ← rltObj_symmOuter Q c x]
  exact sInf_le ⟨symmOuter x, symmOuter_mem_rltFiber hx, rfl⟩

/-- Projection infimum identity $\ell_R^* = \inf_{x \in F} \ell_R(x)$
(`\eqref{conv_underest_2}`). -/
theorem rltOptVal_eq_iInf_rltUnderestimator (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltOptVal Q c G g H h = ⨅ x ∈ qpFeasible G g H h, rltUnderestimator Q c G g H h x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    rw [rltUnderestimator_eq_sInf_rltFiber]
    refine le_sInf ?_; rintro _ ⟨X, hX, rfl⟩
    exact rltOptVal_le_of_mem hX
  · rw [rltOptVal_def, le_sInf_iff]
    rintro _ ⟨⟨x, X⟩, hz, rfl⟩
    have hx : x ∈ qpFeasible G g H h := fst_mem_qpFeasible_of_mem_rltFeasible hz
    refine (iInf₂_le x hx).trans ?_
    rw [rltUnderestimator_eq_sInf_rltFiber]
    exact sInf_le ⟨X, hz, rfl⟩

end FiberAndUnderestimator

/-! ### Parametric dual `(RLT-D)(x)` and strong duality on fibers -/
section FiberDuality
section FiberDualFeasible
variable {n m p : Type*} [Fintype m] [Fintype p]
/-- Feasibility predicate for a dual pair `(R, S)` of `(RLT-D)(x)`: `S` is entrywise nonnegative
and `Rᵀ Hᵀ + H R + G S Gᵀ = Q`. -/
def IsRLTFiberDualFeasible (Q : Matrix.SymmFrobenius n) (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m) : Prop :=
  (∀ i j, 0 ≤ S.toMatrix i j) ∧ Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix
lemma isRLTFiberDualFeasible_def (Q : Matrix.SymmFrobenius n) (G : Matrix n m ℝ)
    (H : Matrix n p ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m) :
    IsRLTFiberDualFeasible Q G H R S =
      ((∀ i j, 0 ≤ S.toMatrix i j) ∧ Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix) := rfl
@[simp, grind =] lemma isRLTFiberDualFeasible_iff {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {H : Matrix n p ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m} :
    IsRLTFiberDualFeasible Q G H R S ↔
      (∀ i j, 0 ≤ S.toMatrix i j) ∧ Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix := Iff.rfl
end FiberDualFeasible
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
/-- Objective function $h^\top R x + g^\top S G^\top x - \frac{1}{2} g^\top S g$ of
`(RLT-D)(x)`. -/
noncomputable def rltFiberDualObj (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ)
    (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m) (x : n → ℝ) : ℝ :=
  h ⬝ᵥ (R *ᵥ x) + g ⬝ᵥ (S.toMatrix *ᵥ (Gᵀ *ᵥ x)) - (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g))
lemma rltFiberDualObj_def (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ)
    (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m) (x : n → ℝ) :
    rltFiberDualObj G g h R S x =
      h ⬝ᵥ (R *ᵥ x) + g ⬝ᵥ (S.toMatrix *ᵥ (Gᵀ *ᵥ x)) -
        (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g)) := rfl

/-- Extended-real optimal value of the parametric dual `(RLT-D)(x)`. -/
noncomputable def rltFiberDualOptVal (Q : Matrix.SymmFrobenius n) (G : Matrix n m ℝ)
    (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) : EReal :=
  sSup {val : EReal | ∃ (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
    IsRLTFiberDualFeasible Q G H R S ∧ val = (rltFiberDualObj G g h R S x : EReal)}

lemma rltFiberDualOptVal_def (Q : Matrix.SymmFrobenius n) (G : Matrix n m ℝ)
    (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltFiberDualOptVal Q G g H h x =
      sSup {val : EReal | ∃ (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
        IsRLTFiberDualFeasible Q G H R S ∧ val = (rltFiberDualObj G g h R S x : EReal)} := rfl

lemma le_rltFiberDualOptVal_of_isRLTFiberDualFeasible {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {x : n → ℝ}
    {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTFiberDualFeasible Q G H R S) :
    (rltFiberDualObj G g h R S x : EReal) ≤ rltFiberDualOptVal Q G g H h x := by
  rw [rltFiberDualOptVal_def]; exact le_sSup ⟨R, S, hd, rfl⟩

lemma rltFiberDualOptVal_eq_bot_iff (Q : Matrix.SymmFrobenius n) (G : Matrix n m ℝ)
    (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltFiberDualOptVal Q G g H h x = ⊥ ↔
      ¬ ∃ (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m), IsRLTFiberDualFeasible Q G H R S := by
  rw [rltFiberDualOptVal_def]; constructor
  · rintro hbot ⟨R, S, hd⟩
    have hle : (rltFiberDualObj G g h R S x : EReal) ≤
        sSup {val : EReal | ∃ (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
          IsRLTFiberDualFeasible Q G H R S ∧ val = (rltFiberDualObj G g h R S x : EReal)} :=
      le_sSup ⟨R, S, hd, rfl⟩
    rw [hbot] at hle
    exact (EReal.bot_lt_coe _).not_ge hle
  · intro hno
    have hemp : {val : EReal | ∃ (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
        IsRLTFiberDualFeasible Q G H R S ∧ val = (rltFiberDualObj G g h R S x : EReal)} = ∅ := by
      ext val; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, S, hd, _⟩; exact hno ⟨R, S, hd⟩
    rw [hemp, sSup_empty]

/-- Algebraic gap identity on the fiber `rltFiber G g H h x`. -/
theorem inner_sub_rltFiberDualObj_eq {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hX : X ∈ rltFiber G g H h x)
    {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hQ : Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix) :
    (1 / 2 : ℝ) * inner ℝ Q X - rltFiberDualObj G g h R S x =
      (1 / 2 : ℝ) * ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g x X i j := by
  have hgap := rltObj_sub_rltDualObj_eq (c := -Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g)) hX
    (u := 0) (w := 0) (by simp [Matrix.neg_mulVec]) hQ
  have hcx : (-Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g)) ⬝ᵥ x =
      -(h ⬝ᵥ (R *ᵥ x)) - g ⬝ᵥ (S.toMatrix *ᵥ (Gᵀ *ᵥ x)) := by
    rw [sub_dotProduct, Matrix.neg_mulVec, neg_dotProduct]
    conv_lhs =>
      arg 1; arg 1; rw [mulVec_dotProduct_eq, Matrix.transpose_transpose]
    conv_lhs =>
      arg 2; rw [mulVec_dotProduct_eq (A := G), mulVec_dotProduct_eq (A := S.toMatrix),
        S.transpose_toMatrix]
  simp only [rltObj_def, rltDualObj_def, rltFiberDualObj_def, zero_dotProduct, hcx] at hgap ⊢
  linarith

/-- Weak duality on `rltFiber G g H h x`. -/
theorem rltFiberDualObj_le_inner {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hX : X ∈ rltFiber G g H h x)
    {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTFiberDualFeasible Q G H R S) :
    rltFiberDualObj G g h R S x ≤ (1 / 2 : ℝ) * inner ℝ Q X := by
  obtain ⟨_, _, _, hQmat⟩ := mem_rltFeasible_iff.mp hX
  obtain ⟨hS, hQ⟩ := isRLTFiberDualFeasible_iff.mp hd
  have hgap := inner_sub_rltFiberDualObj_eq hX hQ
  have hnn : 0 ≤ ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g x X i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS i j) (hQmat i j)
  linarith

/-- Extended-real weak duality on `rltFiber G g H h x`. -/
theorem rltFiberDualOptVal_le_rltUnderestimator0 (Q : Matrix.SymmFrobenius n)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    rltFiberDualOptVal Q G g H h x ≤ rltUnderestimator0 Q G g H h x := by
  rw [rltFiberDualOptVal_def]; refine sSup_le ?_; rintro _ ⟨R, S, hd, rfl⟩
  exact le_rltUnderestimator0_iff.mpr fun _ hX ↦ rltFiberDualObj_le_inner hX hd

/-- Lower-bound Farkas certificate for `(RLT)(x)`. -/
theorem exists_isRLTFiberDualFeasible_le_of_forall_le {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) {δ : ℝ}
    (hδ : ∀ X ∈ rltFiber G g H h x, δ ≤ (1 / 2 : ℝ) * inner ℝ Q X) :
    ∃ (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
      IsRLTFiberDualFeasible Q G H R S ∧ δ ≤ rltFiberDualObj G g h R S x := by
  classical
  have hGYG_sum (Ymat : Matrix n n ℝ) (i j : m) :
      (Gᵀ * Ymat * G) i j = ∑ a : n, ∑ b : n, G a i * G b j * Ymat a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hfeas : ∃ Y, fiberFarkasA G H *ᵥ Y ≤ fiberFarkasRhs G g h x := by
    obtain ⟨_, _, hHX₀, hQ₀⟩ := mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hx)
    refine ⟨fun ab ↦ (symmOuter x).toMatrix ab.1 ab.2, ?_⟩
    rintro ((kb | kb) | (ij | ab))
    · change (fiberFarkasA G H *ᵥ _) (Sum.inl (Sum.inl kb)) ≤ h kb.1 * x kb.2
      rw [fiberFarkasA_pos]; have hkb := congrFun (congrFun hHX₀ kb.1) kb.2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply] at hkb; linarith
    · change (fiberFarkasA G H *ᵥ _) (Sum.inl (Sum.inr kb)) ≤ -(h kb.1 * x kb.2)
      rw [fiberFarkasA_neg]; have hkb := congrFun (congrFun hHX₀ kb.1) kb.2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply] at hkb; linarith
    · change (fiberFarkasA G H *ᵥ _) (Sum.inr (Sum.inl ij)) ≤
        g ij.1 * g ij.2 - (Gᵀ *ᵥ x) ij.1 * g ij.2 - g ij.1 * (Gᵀ *ᵥ x) ij.2
      rw [fiberFarkasA_quad]; have hq := hQ₀ ij.1 ij.2; rw [rltQuadMat_apply, hGYG_sum] at hq
      linarith
    · change (fiberFarkasA G H *ᵥ _) (Sum.inr (Sum.inr ab)) ≤ 0
      rw [fiberFarkasA_symm, (symmOuter x).toMatrix_apply_comm ab.1 ab.2, sub_self]
  have hvalid : ∀ Y, fiberFarkasA G H *ᵥ Y ≤ fiberFarkasRhs G g h x →
      fiberFarkasObj Q ⬝ᵥ Y ≤ -δ := by
    intro Y hy
    let Ymat : Matrix n n ℝ := Matrix.of fun a b ↦ Y (a, b)
    have hYsymm : Ymat.IsSymm := by
      ext a b
      have h1 : (fiberFarkasA G H *ᵥ Y) (Sum.inr (Sum.inr (a, b))) ≤ 0 := hy _
      have h2 : (fiberFarkasA G H *ᵥ Y) (Sum.inr (Sum.inr (b, a))) ≤ 0 := hy _
      rw [fiberFarkasA_symm] at h1 h2
      simp only [Matrix.transpose_apply, Ymat, Matrix.of_apply]; linarith
    let X : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm Ymat hYsymm
    have hX : X ∈ rltFiber G g H h x := by
      rw [mem_rltFiber_iff, mem_rltFeasible_iff]
      refine ⟨hx.1, hx.2, ?_, fun i j ↦ ?_⟩
      · ext k b
        have h1 : (fiberFarkasA G H *ᵥ Y) (Sum.inl (Sum.inl (k, b))) ≤ h k * x b := hy _
        have h2 : (fiberFarkasA G H *ᵥ Y) (Sum.inl (Sum.inr (k, b))) ≤ -(h k * x b) := hy _
        rw [fiberFarkasA_pos] at h1; rw [fiberFarkasA_neg] at h2
        simp only [X, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Ymat, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.vecMulVec_apply]; linarith
      · have hq : (fiberFarkasA G H *ᵥ Y) (Sum.inr (Sum.inl (i, j))) ≤
            g i * g j - (Gᵀ *ᵥ x) i * g j - g i * (Gᵀ *ᵥ x) j := hy _
        rw [fiberFarkasA_quad] at hq; rw [rltQuadMat_apply, hGYG_sum]
        have hsum_eq : (∑ a : n, ∑ b : n, G a i * G b j * X.toMatrix a b) =
            ∑ a : n, ∑ b : n, G a i * G b j * Y (a, b) := rfl
        rw [hsum_eq]; linarith
    have hobj := hδ X hX; rw [Matrix.SymmFrobenius.inner_eq_sum] at hobj
    have hdot : fiberFarkasObj Q ⬝ᵥ Y =
        -((1 / 2 : ℝ) * ∑ a : n, ∑ b : n, Q.toMatrix a b * X.toMatrix a b) := by
      simp only [fiberFarkasObj, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [X, Ymat]; rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply]; ring
    linarith
  obtain ⟨ξ, hξ_nonneg, hAξ, hξ_rhs⟩ :=
    ((fiberFarkasA G H).farkas_affine hfeas (fiberFarkasObj Q) (-δ)).mp hvalid
  let R₁ : p × n → ℝ := fun kb ↦ ξ (Sum.inl (Sum.inl kb))
  let R₂ : p × n → ℝ := fun kb ↦ ξ (Sum.inl (Sum.inr kb))
  let R : Matrix p n ℝ := Matrix.of fun k b ↦ R₂ (k, b) - R₁ (k, b)
  let ξ₄ : m × m → ℝ := fun ij ↦ ξ (Sum.inr (Sum.inl ij))
  let ξ₅ : n × n → ℝ := fun ab ↦ ξ (Sum.inr (Sum.inr ab))
  let Smat : Matrix m m ℝ := Matrix.of fun i j ↦ ξ₄ (i, j) + ξ₄ (j, i)
  have hSmat_symm : Smat.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Smat, Matrix.of_apply]; ring
  let S : Matrix.SymmFrobenius m := Matrix.SymmFrobenius.ofIsSymm Smat hSmat_symm
  refine ⟨R, S, ⟨fun i j ↦ add_nonneg (hξ_nonneg _) (hξ_nonneg _), fiberFarkas_dual_Q hAξ⟩, ?_⟩
  have hξ_sub : ξ = Sum.elim (Sum.elim R₁ R₂) (Sum.elim ξ₄ ξ₅) := by
    ext ((kb | kb) | (ij | ab)) <;> rfl
  unfold fiberFarkasRhs at hξ_rhs
  rw [hξ_sub, sumElim_dotProduct, sumElim_dotProduct, sumElim_dotProduct, dotProduct_zero,
    add_zero] at hξ_rhs
  have hrhs₁ : R₁ ⬝ᵥ (fun kb : p × n ↦ h kb.1 * x kb.2) +
      R₂ ⬝ᵥ (fun kb : p × n ↦ -(h kb.1 * x kb.2)) = -(h ⬝ᵥ (R *ᵥ x)) := by
    simp only [dotProduct, Fintype.sum_prod_type, Matrix.mulVec, R, Matrix.of_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hrhs₂ : ξ₄ ⬝ᵥ (fun ij : m × m ↦
      g ij.1 * g ij.2 - (Gᵀ *ᵥ x) ij.1 * g ij.2 - g ij.1 * (Gᵀ *ᵥ x) ij.2) =
      (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g)) - g ⬝ᵥ (S.toMatrix *ᵥ (Gᵀ *ᵥ x)) := by
    have hsym_quad (u w : m → ℝ) :
        u ⬝ᵥ (S.toMatrix *ᵥ w) = ∑ i : m, ∑ j : m, ξ₄ (i, j) * (u i * w j + w i * u j) := by
      have h1 : u ⬝ᵥ (S.toMatrix *ᵥ w) =
          (∑ i : m, ∑ j : m, ξ₄ (i, j) * (u i * w j)) +
            (∑ i : m, ∑ j : m, ξ₄ (j, i) * (u i * w j)) := by
        simp only [S, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Smat, dotProduct, Matrix.mulVec,
          Matrix.of_apply, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      have h2 : (∑ i : m, ∑ j : m, ξ₄ (j, i) * (u i * w j)) =
          ∑ i : m, ∑ j : m, ξ₄ (i, j) * (w i * u j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsym_quad g g, hsym_quad g (Gᵀ *ᵥ x)]
    simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [rltFiberDualObj_def]; linarith

/-- Strong linear programming duality between `(RLT)(x)` and `(RLT-D)(x)` for every
`x ∈ qpFeasible G g H h`. -/
theorem rltUnderestimator0_eq_rltFiberDualOptVal {Q : Matrix.SymmFrobenius n}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    rltUnderestimator0 Q G g H h x = rltFiberDualOptVal Q G g H h x := by
  refine le_antisymm ?_ (rltFiberDualOptVal_le_rltUnderestimator0 Q G g H h x)
  cases hval : rltUnderestimator0 Q G g H h x with
  | bot => exact bot_le
  | coe δ =>
    obtain ⟨R, S, hd, hle⟩ :=
      exists_isRLTFiberDualFeasible_le_of_forall_le hx (le_rltUnderestimator0_iff.mp hval.symm.le)
    exact (EReal.coe_le_coe_iff.mpr hle).trans (le_rltFiberDualOptVal_of_isRLTFiberDualFeasible hd)
  | top =>
    exact False.elim ((EReal.coe_lt_top _).not_ge
      (hval ▸ rltUnderestimator0_le_inner_of_mem (symmOuter_mem_rltFiber hx)))

end FiberDuality

/-! ### Uniform unboundedness and piecewise-linear convexity of `rltUnderestimator` -/

section UnderestimatorProperties

/-- **Lemma 5.1**: if `x₀ ∈ qpFeasible G g H h` satisfies
`rltUnderestimator Q c G g H h x₀ = ⊥`, then `rltUnderestimator Q c G g H h x = ⊥` for every
`x ∈ qpFeasible G g H h`, and `rltOptVal Q c G g H h = ⊥`. -/
theorem rltUnderestimator_eq_bot_of_exists_eq_bot
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ qpFeasible G g H h)
    (hbot : rltUnderestimator Q c G g H h x₀ = ⊥) :
    (∀ x ∈ qpFeasible G g H h, rltUnderestimator Q c G g H h x = ⊥) ∧
      rltOptVal Q c G g H h = ⊥ := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  have h0_bot : rltUnderestimator0 Q G g H h x₀ = ⊥ := by
    rw [rltUnderestimator_def] at hbot
    cases h0 : rltUnderestimator0 Q G g H h x₀ with
    | bot => rfl
    | coe r => rw [h0, ← EReal.coe_add] at hbot; exact absurd hbot (EReal.coe_ne_bot _)
    | top =>
      rw [h0, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hbot; exact absurd hbot top_ne_bot
  rw [rltUnderestimator0_eq_rltFiberDualOptVal hx₀, rltFiberDualOptVal_eq_bot_iff] at h0_bot
  have hall : ∀ x ∈ qpFeasible G g H h, rltUnderestimator Q c G g H h x = ⊥ := by
    intro x hx
    have hdx : rltUnderestimator0 Q G g H h x = ⊥ := by
      rw [rltUnderestimator0_eq_rltFiberDualOptVal hx, rltFiberDualOptVal_eq_bot_iff]; exact h0_bot
    rw [rltUnderestimator_def, hdx, EReal.add_bot]
  refine ⟨hall, le_antisymm ?_ bot_le⟩
  rw [rltOptVal_eq_iInf_rltUnderestimator]
  exact (iInf₂_le x₀ hx₀).trans (hall x₀ hx₀).le

private def fiberDualPolyFun {n m p : Type*} [Fintype m] [Fintype p]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    (m × m) ⊕ ((n × n) ⊕ (n × n)) → Module.Dual ℝ (Matrix p n ℝ × Matrix.SymmFrobenius m)
  | Sum.inl ij =>
      { toFun := fun RS ↦ RS.2.toMatrix ij.1 ij.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | Sum.inr (Sum.inl ab) =>
      { toFun := fun RS ↦ (RS.1ᵀ * Hᵀ + H * RS.1 + G * RS.2.toMatrix * Gᵀ) ab.1 ab.2
        map_add' := fun RS₁ RS₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.transpose_add, Matrix.add_mul,
            Matrix.mul_add, map_add, Matrix.add_apply]; ring
        map_smul' := fun t RS ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.transpose_smul, Matrix.smul_mul,
            Matrix.mul_smul, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
  | Sum.inr (Sum.inr ab) =>
      { toFun := fun RS ↦ -((RS.1ᵀ * Hᵀ + H * RS.1 + G * RS.2.toMatrix * Gᵀ) ab.1 ab.2)
        map_add' := fun RS₁ RS₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.transpose_add, Matrix.add_mul,
            Matrix.mul_add, map_add, Matrix.add_apply]; ring
        map_smul' := fun t RS ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.transpose_smul, Matrix.smul_mul,
            Matrix.mul_smul, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }

private def fiberDualPolyBound {n m : Type*} (Q : Matrix.SymmFrobenius n) :
    (m × m) ⊕ ((n × n) ⊕ (n × n)) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ab) => Q.toMatrix ab.1 ab.2
  | Sum.inr (Sum.inr ab) => -Q.toMatrix ab.1 ab.2

private lemma mem_polyhedron_fiberDual_iff {n m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix.SymmFrobenius n) (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (RS : Matrix p n ℝ × Matrix.SymmFrobenius m) :
    RS ∈ TauCeti.polyhedron (fiberDualPolyFun G H) (fiberDualPolyBound Q) ↔
      IsRLTFiberDualFeasible Q G H RS.1 RS.2 := by
  simp only [TauCeti.mem_polyhedron, Sum.forall, Prod.forall, fiberDualPolyFun,
    fiberDualPolyBound, LinearMap.coe_mk, AddHom.coe_mk, isRLTFiberDualFeasible_iff,
    neg_le_neg_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ Matrix.ext fun a b ↦ le_antisymm (h2 a b) (h1 a b),
      fun h ↦ ⟨fun a b ↦ (congrFun (congrFun h a) b).ge, fun a b ↦ (congrFun (congrFun h a) b).le⟩⟩

/-- **Lemma 5.2 (`\label{piecewise_lin}`, polyhedral envelope)**: if `x₀ ∈ qpFeasible G g H h` has
`rltUnderestimator Q c G g H h x₀ ≠ ⊥`, then `rltUnderestimator Q c G g H h` is finite on
`qpFeasible G g H h` and equals the pointwise supremum of a nonempty finite family of real
affine functions on `qpFeasible G g H h`. -/
theorem exists_finset_rltUnderestimator_eq_iInf_affine
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ qpFeasible G g H h)
    (hne_bot : rltUnderestimator Q c G g H h x₀ ≠ ⊥) :
    ∃ S : Finset ((n → ℝ) →ᵃ[ℝ] ℝ), S.Nonempty ∧
      ∀ x ∈ qpFeasible G g H h,
        rltUnderestimator Q c G g H h x ≠ ⊤ ∧
        rltUnderestimator Q c G g H h x ≠ ⊥ ∧
        rltUnderestimator Q c G g H h x = ⨆ φ ∈ S, (φ x : EReal) := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  have hnot_bot_all : ∀ x ∈ qpFeasible G g H h, rltUnderestimator Q c G g H h x ≠ ⊥ :=
    fun x hx hbot ↦ hne_bot ((rltUnderestimator_eq_bot_of_exists_eq_bot hx hbot).1 x₀ hx₀)
  have h0_ne_bot : rltUnderestimator0 Q G g H h x₀ ≠ ⊥ := fun h0 ↦
    hne_bot (by rw [rltUnderestimator_def, h0, EReal.add_bot])
  have hd_ne_bot : rltFiberDualOptVal Q G g H h x₀ ≠ ⊥ := by
    rwa [← rltUnderestimator0_eq_rltFiberDualOptVal hx₀]
  have hpoly_ne :
      (TauCeti.polyhedron (fiberDualPolyFun G H) (fiberDualPolyBound Q)).Nonempty := by
    by_contra hemp; apply hd_ne_bot
    rw [rltFiberDualOptVal_eq_bot_iff]; rintro ⟨R, S, hd⟩
    exact hemp ⟨(R, S), (mem_polyhedron_fiberDual_iff Q G H (R, S)).mpr hd⟩
  obtain ⟨s, _, v, hs, _, hmin_fam, _, hv_mem, hdecomp⟩ :=
    exists_minimalFace_reps_polyhedron_decomp hpoly_ne
  let i₀ : Fin s := ⟨0, hs⟩
  let φ : Fin s → (n → ℝ) →ᵃ[ℝ] ℝ := fun i ↦
    { toFun := fun x ↦ c ⬝ᵥ x + rltFiberDualObj G g h (v i).1 (v i).2 x
      linear :=
        { toFun := fun x ↦
            c ⬝ᵥ x + h ⬝ᵥ ((v i).1 *ᵥ x) + g ⬝ᵥ ((v i).2.toMatrix *ᵥ (Gᵀ *ᵥ x))
          map_add' := fun x y ↦ by simp only [dotProduct_add, Matrix.mulVec_add]; ring
          map_smul' := fun t x ↦ by
            simp only [dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_vadd' := fun p x ↦ by
        simp only [vadd_eq_add, rltFiberDualObj_def, dotProduct_add, Matrix.mulVec_add,
          LinearMap.coe_mk, AddHom.coe_mk]; ring }
  refine ⟨Finset.univ.image φ, ⟨φ i₀, Finset.mem_image_of_mem φ (Finset.mem_univ i₀)⟩, ?_⟩
  intro x hx
  have hnb : rltUnderestimator Q c G g H h x ≠ ⊥ := hnot_bot_all x hx
  have hnt : rltUnderestimator Q c G g H h x ≠ ⊤ := fun htop ↦
    (EReal.coe_lt_top (qpObj Q c x)).not_ge (htop ▸ rltUnderestimator_le_qpObj hx)
  refine ⟨hnt, hnb, ?_⟩
  have h0_fin : ∃ μ : ℝ, rltUnderestimator0 Q G g H h x = (μ : EReal) := by
    cases h0 : rltUnderestimator0 Q G g H h x with
    | bot => exact False.elim (hnb (by rw [rltUnderestimator_def, h0, EReal.add_bot]))
    | coe μ => exact ⟨μ, rfl⟩
    | top =>
      exact False.elim (hnt (by rw [rltUnderestimator_def, h0,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]))
  obtain ⟨μ, hμ⟩ := h0_fin
  have hdual_eq : rltFiberDualOptVal Q G g H h x = (μ : EReal) := by
    rw [← rltUnderestimator0_eq_rltFiberDualOptVal hx, hμ]
  let Lx : (Matrix p n ℝ × Matrix.SymmFrobenius m) →ₗ[ℝ] ℝ :=
    { toFun := fun dRS ↦
        h ⬝ᵥ (dRS.1 *ᵥ x) + g ⬝ᵥ (dRS.2.toMatrix *ᵥ (Gᵀ *ᵥ x)) -
          (1 / 2 : ℝ) * (g ⬝ᵥ (dRS.2.toMatrix *ᵥ g))
      map_add' := fun d₁ d₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, dotProduct_add, map_add]; ring
      map_smul' := fun t d ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mulVec, dotProduct_smul, map_smul,
          smul_eq_mul, RingHom.id_apply]; ring }
  have hvi_poly (i : Fin s) :
      v i ∈ TauCeti.polyhedron (fiberDualPolyFun G H) (fiberDualPolyBound Q) :=
    (hmin_fam i).isFace.subset (hv_mem i)
  have hrec_nonpos : ∀ dRS ∈ Set.recessionCone ℝ
      (TauCeti.polyhedron (fiberDualPolyFun G H) (fiberDualPolyBound Q)), Lx dRS ≤ 0 := by
    intro dRS hdRS; by_contra hgt; push Not at hgt
    let base : ℝ := rltFiberDualObj G g h (v i₀).1 (v i₀).2 x
    let t : ℝ := max 0 ((μ - base + 1) / Lx dRS)
    have hmem_t : v i₀ + t • dRS ∈
        TauCeti.polyhedron (fiberDualPolyFun G H) (fiberDualPolyBound Q) :=
      Set.mem_recessionCone.mp hdRS (v i₀) (hvi_poly i₀) t (le_max_left 0 _)
    have hd_t : IsRLTFiberDualFeasible Q G H (v i₀ + t • dRS).1 (v i₀ + t • dRS).2 :=
      (mem_polyhedron_fiberDual_iff Q G H _).mp hmem_t
    have hle_μ : rltFiberDualObj G g h (v i₀ + t • dRS).1 (v i₀ + t • dRS).2 x ≤ μ :=
      EReal.coe_le_coe_iff.mp (hdual_eq ▸ le_rltFiberDualOptVal_of_isRLTFiberDualFeasible hd_t)
    have hobj_t : rltFiberDualObj G g h (v i₀ + t • dRS).1 (v i₀ + t • dRS).2 x =
        base + t * Lx dRS := by
      simp only [base, Lx, rltFiberDualObj_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        map_add, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hmul : μ - base + 1 ≤ t * Lx dRS := by
      have h := (div_le_iff₀ hgt).mp (le_max_right (0 : ℝ) ((μ - base + 1) / Lx dRS))
      linarith [mul_comm t (Lx dRS)]
    linarith
  let M_sup : ℝ := Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
    (fun i ↦ rltFiberDualObj G g h (v i).1 (v i).2 x)
  have hμ_eq_M : μ = M_sup := by
    refine le_antisymm ?_ ?_
    · rw [← EReal.coe_le_coe_iff, ← hdual_eq, rltFiberDualOptVal_def]
      refine sSup_le ?_; rintro _ ⟨R, S, hd, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hRS_poly : (R, S) ∈
          TauCeti.polyhedron (fiberDualPolyFun G H) (fiberDualPolyBound Q) :=
        (mem_polyhedron_fiberDual_iff Q G H (R, S)).mpr hd
      rw [hdecomp] at hRS_poly
      obtain ⟨w, hw, dRS, hdRS, heq⟩ := hRS_poly
      have hconv_le : rltFiberDualObj G g h w.1 w.2 x ≤ M_sup := by
        have hsub : convexHull ℝ (Set.range v) ⊆
            {z | rltFiberDualObj G g h z.1 z.2 x ≤ M_sup} := by
          refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩
            exact Finset.le_sup' (fun j ↦ rltFiberDualObj G g h (v j).1 (v j).2 x)
              (Finset.mem_univ i)
          · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
            have hlin : rltFiberDualObj G g h (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2 x =
                a * rltFiberDualObj G g h z₁.1 z₁.2 x +
                  b * rltFiberDualObj G g h z₂.1 z₂.2 x := by
              simp only [rltFiberDualObj_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
                Prod.smul_snd, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
                dotProduct_smul, map_add, map_smul, smul_eq_mul]; ring
            change rltFiberDualObj G g h (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2 x ≤ M_sup
            rw [hlin]
            have h1 : a * rltFiberDualObj G g h z₁.1 z₁.2 x ≤ a * M_sup :=
              mul_le_mul_of_nonneg_left hz₁ ha
            have h2 : b * rltFiberDualObj G g h z₂.1 z₂.2 x ≤ b * M_sup :=
              mul_le_mul_of_nonneg_left hz₂ hb
            linarith [show a * M_sup + b * M_sup = M_sup by linear_combination M_sup * hab]
        exact hsub hw
      have hsplit : rltFiberDualObj G g h R S x = rltFiberDualObj G g h w.1 w.2 x + Lx dRS := by
        have hR : R = (w + dRS).1 := congrArg Prod.fst heq.symm
        have hS : S = (w + dRS).2 := congrArg Prod.snd heq.symm
        rw [hR, hS]
        simp only [Lx, rltFiberDualObj_def, Prod.fst_add, Prod.snd_add, Matrix.add_mulVec,
          dotProduct_add, map_add, LinearMap.coe_mk, AddHom.coe_mk]; ring
      linarith [hrec_nonpos dRS hdRS]
    · have hle : M_sup ≤ μ := Finset.sup'_le _ _ fun i _ ↦ by
        have h1 := le_rltFiberDualOptVal_of_isRLTFiberDualFeasible (g := g) (h := h) (x := x)
          ((mem_polyhedron_fiberDual_iff Q G H (v i)).mp (hvi_poly i))
        rw [hdual_eq, EReal.coe_le_coe_iff] at h1; exact h1
      exact hle
  rw [rltUnderestimator_def, hμ, ← EReal.coe_add, hμ_eq_M]
  refine le_antisymm ?_ ?_
  · obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩
        (fun i ↦ rltFiberDualObj G g h (v i).1 (v i).2 x)
    have hval_eq : (c ⬝ᵥ x + M_sup : ℝ) = φ i_max x := by
      dsimp only [φ, AffineMap.coe_mk]; linarith
    rw [hval_eq]
    exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Finset.univ.image φ) ↦ (ψ x : EReal))
      (φ i_max) (Finset.mem_image_of_mem φ (Finset.mem_univ i_max))
  · refine iSup₂_le fun ψ hψ ↦ ?_
    rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
    rw [EReal.coe_le_coe_iff]
    dsimp only [φ, AffineMap.coe_mk]
    linarith [Finset.le_sup' (fun j ↦ rltFiberDualObj G g h (v j).1 (v j).2 x) (Finset.mem_univ i)]

/-- **Lemma 5.2 (`\label{piecewise_lin}`, convexity)**: if `x₀ ∈ qpFeasible G g H h` satisfies
`rltUnderestimator Q c G g H h x₀ ≠ ⊥`, then `x ↦ (rltUnderestimator Q c G g H h x).toReal` is
convex on `qpFeasible G g H h`. -/
theorem convexOn_rltUnderestimator
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ qpFeasible G g H h)
    (hne_bot : rltUnderestimator Q c G g H h x₀ ≠ ⊥) :
    ConvexOn ℝ (qpFeasible G g H h) (fun x ↦ (rltUnderestimator Q c G g H h x).toReal) := by
  obtain ⟨S, hS_ne, hS_eq⟩ := exists_finset_rltUnderestimator_eq_iInf_affine hx₀ hne_bot
  have htoReal (x : n → ℝ) (hx : x ∈ qpFeasible G g H h) :
      (rltUnderestimator Q c G g H h x).toReal = S.sup' hS_ne (fun φ ↦ φ x) := by
    obtain ⟨_, _, hsup⟩ := hS_eq x hx
    obtain ⟨φ_max, hφ_max, hmax⟩ := Finset.exists_mem_eq_sup' hS_ne (fun φ ↦ φ x)
    have heq_ereal : rltUnderestimator Q c G g H h x =
        ((S.sup' hS_ne (fun φ ↦ φ x) : ℝ) : EReal) := by
      rw [hsup]
      refine le_antisymm
        (iSup₂_le fun φ hφ ↦ EReal.coe_le_coe_iff.mpr (Finset.le_sup' (fun ψ ↦ ψ x) hφ)) ?_
      rw [hmax]
      exact le_iSup₂ (f := fun ψ (_ : ψ ∈ S) ↦ (ψ x : EReal)) φ_max hφ_max
    rw [heq_ereal, EReal.toReal_coe]
  refine ⟨convex_qpFeasible G g H h, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [htoReal x hx, htoReal y hy,
    htoReal (a • x + b • y) (convex_qpFeasible G g H h hx hy ha hb hab)]
  refine Finset.sup'_le _ _ fun φ hφ ↦ ?_
  have haff : φ (a • x + b • y) = a * φ x + b * φ y := by
    have hcomb : a • x + b • y = (b • (y - x)) +ᵥ x := by
      rw [vadd_eq_add]; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination x i * hab
    rw [hcomb, φ.map_vadd, map_smul, LinearMap.map_sub, smul_eq_mul, vadd_eq_add]
    have h1 : φ y = φ.linear y - φ.linear x + φ x := by
      have hyx : y = (y - x) +ᵥ x := by rw [vadd_eq_add]; abel
      conv_lhs => rw [hyx, φ.map_vadd]
      rw [vadd_eq_add, LinearMap.map_sub]
    linear_combination -b * h1 - φ x * hab
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun ψ ↦ ψ x) hφ) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun ψ ↦ ψ y) hφ) hb)
end UnderestimatorProperties
/-! ### Frank–Wolfe quadratic attainment and Proposition 5.1 exactness conditions -/
section FrankWolfeAndExactness
private lemma finrank_direction_affineSpan_lt_of_dotProduct_eq {n : Type*} [Fintype n]
    {F F' : Set (n → ℝ)} (hsub : F' ⊆ F) {x₀ y_out u : n → ℝ}
    (hx₀ : x₀ ∈ F') (hy_out : y_out ∈ F)
    (horth : ∀ y ∈ F', u ⬝ᵥ (y - x₀) = 0) (hne_out : u ⬝ᵥ (y_out - x₀) ≠ 0) :
    Module.finrank ℝ (affineSpan ℝ F').direction <
      Module.finrank ℝ (affineSpan ℝ F).direction := by
  let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ u ⬝ᵥ v, map_add' := dotProduct_add u,
      map_smul' := fun t v ↦ dotProduct_smul t u v }
  have hdir_le : (affineSpan ℝ F').direction ≤ (affineSpan ℝ F).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ hsub)
  have hdir_ker : (affineSpan ℝ F').direction ≤ LinearMap.ker φ := by
    have hle : affineSpan ℝ F' ≤ AffineSubspace.mk' x₀ (LinearMap.ker φ) := by
      refine affineSpan_le.mpr fun y hy ↦ ?_
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub]
      exact horth y hy
    simpa only [AffineSubspace.direction_mk'] using AffineSubspace.direction_le hle
  have hmem_F : y_out -ᵥ x₀ ∈ (affineSpan ℝ F).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hy_out)
      (subset_affineSpan ℝ F (hsub hx₀))
  have hnot_F' : y_out -ᵥ x₀ ∉ (affineSpan ℝ F').direction := fun hmem ↦
    hne_out (by simpa only [φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub]
      using hdir_ker hmem)
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hdir_le fun heq ↦ hnot_F' (heq ▸ hmem_F))

private lemma qpFeasible_add_eq {n m p : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (w : n → ℝ) (α : ℝ) :
    qpFeasible G g (Matrix.fromCols H (Matrix.of fun r (_ : Unit) ↦ w r))
      (Sum.elim h (fun _ : Unit ↦ α)) = {x ∈ qpFeasible G g H h | w ⬝ᵥ x = α} := by
  ext x; simp only [mem_qpFeasible_iff, Set.mem_ofPred_eq, Sum.forall,
    Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr,
    funext_iff, Unique.forall_iff]
  have hw_mv : ((Matrix.of fun r (_ : Unit) ↦ w r)ᵀ *ᵥ x) () = w ⬝ᵥ x := by
    simp [Matrix.mulVec, dotProduct]
  rw [hw_mv]
  exact ⟨fun ⟨hG, hH, hw⟩ ↦ ⟨⟨hG, fun k ↦ hH k⟩, hw⟩,
    fun ⟨⟨hG, hH⟩, hw⟩ ↦ ⟨hG, fun k ↦ hH k, hw⟩⟩

private lemma tendsto_mul_inv_zero_of_bdd {f g : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ j, |f j| ≤ B) (hg_pos : ∀ j, 0 < g j)
    (hg_inv : Filter.Tendsto (fun j ↦ (g j)⁻¹) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ f j / g j) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hg_inv.eventually
    (Metric.ball_mem_nhds 0 (div_pos hε hB)))
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hg_pos j), div_eq_mul_inv]
  have hinv : (g j)⁻¹ < ε / B := by
    have h1 := hJ j hj; rwa [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (hg_pos j))] at h1
  calc |f j| * (g j)⁻¹
    _ ≤ B * (g j)⁻¹ := mul_le_mul_of_nonneg_right (hf j) (inv_nonneg.mpr (hg_pos j).le)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hinv hB
    _ = ε := mul_div_cancel₀ _ hB.ne'

private lemma exists_isMinOn_qpObj_of_finrank_le {n : Type*} [Fintype n]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ} :
    ∀ (k : ℕ) {m p : Type*} [Finite m] [Finite p]
      {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ},
      (qpFeasible G g H h).Nonempty →
      BddBelow ((qpObj Q c) '' qpFeasible G g H h) →
      Module.finrank ℝ (affineSpan ℝ (qpFeasible G g H h)).direction ≤ k →
      ∃ x ∈ qpFeasible G g H h, IsMinOn (qpObj Q c) (qpFeasible G g H h) x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m p _ _ G g H h hne hbdd hdim
    classical
    let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
    let F := qpFeasible G g H h
    let C := qpRecession G H
    by_cases hline : ∃ u : n → ℝ, u ≠ 0 ∧ u ∈ C ∧ -u ∈ C
    · obtain ⟨u, hu0, huC, hnuC⟩ := hline
      obtain ⟨M, hM⟩ := id hbdd
      have h1_u (x : n → ℝ) (hx : x ∈ F) :=
        quad_nonneg_of_forall_add_smul_bddBelow (Q := Q) (c := c) (x := x) (d := u)
          fun t ht ↦ hM ⟨x + t • u, add_smul_mem_qpFeasible hx huC ht, rfl⟩
      have hline_mem (x : n → ℝ) (hx : x ∈ F) (t : ℝ) : x + t • u ∈ F := by
        rcases le_or_gt 0 t with ht | ht
        · exact add_smul_mem_qpFeasible hx huC ht
        · rw [show x + t • u = x + (-t) • (-u) by module]
          exact add_smul_mem_qpFeasible hx hnuC (neg_nonneg.mpr ht.le)
      have hcut (w : n → ℝ) (α : ℝ) (hw_dot : w ⬝ᵥ u ≠ 0)
          (hstep : ∀ x ∈ F, ∃ t : ℝ, w ⬝ᵥ (x + t • u) = α ∧
            qpObj Q c (x + t • u) ≤ qpObj Q c x) :
          ∃ x ∈ qpFeasible G g H h, IsMinOn (qpObj Q c) (qpFeasible G g H h) x := by
        let H' : Matrix n (p ⊕ Unit) ℝ := Matrix.fromCols H (Matrix.of fun r (_ : Unit) ↦ w r)
        let h' : p ⊕ Unit → ℝ := Sum.elim h (fun _ : Unit ↦ α)
        have hF'_eq : qpFeasible G g H' h' = {x ∈ F | w ⬝ᵥ x = α} := qpFeasible_add_eq G g H h w α
        have hF'_sub : qpFeasible G g H' h' ⊆ F := fun _ hx ↦ (hF'_eq ▸ hx).1
        obtain ⟨x₀, hx₀⟩ := hne
        obtain ⟨t₀, ht₀, _⟩ := hstep x₀ hx₀
        have hx₀' : x₀ + t₀ • u ∈ qpFeasible G g H' h' := by
          rw [hF'_eq]; exact ⟨hline_mem x₀ hx₀ t₀, ht₀⟩
        have hx₀'' : x₀ + t₀ • u ∈ {x ∈ F | w ⬝ᵥ x = α} := hF'_eq ▸ hx₀'
        have hdim_lt : Module.finrank ℝ (affineSpan ℝ (qpFeasible G g H' h')).direction < k := by
          refine lt_of_lt_of_le
            (finrank_direction_affineSpan_lt_of_dotProduct_eq hF'_sub hx₀'
              (hline_mem _ (hF'_sub hx₀') 1)
              (fun y hy ↦ by
                have hy' : y ∈ {x ∈ F | w ⬝ᵥ x = α} := hF'_eq ▸ hy
                rw [dotProduct_sub, hy'.2, hx₀''.2, sub_self])
              (by rw [add_sub_cancel_left, one_smul]; exact hw_dot)) hdim
        have hbdd' : BddBelow ((qpObj Q c) '' qpFeasible G g H' h') :=
          BddBelow.mono (Set.image_mono (show qpFeasible G g H' h' ⊆ qpFeasible G g H h from
            hF'_sub)) (by exact hbdd)
        obtain ⟨x_star, hx_star', hmin'⟩ := ih _ hdim_lt ⟨_, hx₀'⟩ hbdd' le_rfl
        refine ⟨x_star, hF'_sub hx_star', fun x hx ↦ ?_⟩
        obtain ⟨tx, htx, hle_x⟩ := hstep x hx
        have hx' : x + tx • u ∈ qpFeasible G g H' h' := by
          rw [hF'_eq]; exact ⟨hline_mem x hx tx, htx⟩
        exact (hmin' hx').trans hle_x
      obtain ⟨x₀_w, hx₀_w⟩ := hne
      rcases eq_or_lt_of_le (h1_u x₀_w hx₀_w).1 with hqu0 | hqu_pos
      · have hu_dot_pos : 0 < u ⬝ᵥ u := by
          refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)) fun heq ↦
            hu0 ?_
          ext i; rw [Pi.zero_apply]
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            mul_self_nonneg (u j)).mp heq.symm i (Finset.mem_univ i))
        refine hcut u 0 hu_dot_pos.ne' fun x hx ↦ ?_
        have h2 := quad_nonneg_of_forall_add_smul_bddBelow (Q := Q) (c := c) (x := x) (d := -u)
          fun t ht ↦ hM ⟨x + t • (-u), add_smul_mem_qpFeasible hx hnuC ht, rfl⟩
        have hneg_q : (-u) ⬝ᵥ (Q.toMatrix *ᵥ (-u)) = u ⬝ᵥ (Q.toMatrix *ᵥ u) := by
          rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
        have hb0 : u ⬝ᵥ (Q.toMatrix *ᵥ x + c) = 0 := by
          have h2b := h2.2 (by rw [hneg_q, ← hqu0]); rw [neg_dotProduct] at h2b
          exact le_antisymm (by linarith) ((h1_u x hx).2 hqu0.symm)
        refine ⟨-((u ⬝ᵥ x) / (u ⬝ᵥ u)), ?_, ?_⟩
        · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; field_simp [hu_dot_pos.ne']; ring
        · rw [qpObj_add_smul, ← hqu0, hb0]; ring_nf; exact le_rfl
      · refine hcut (Q.toMatrix *ᵥ u) (-(u ⬝ᵥ c))
          (by rw [mulVec_dotProduct_eq, Q.transpose_toMatrix]; exact hqu_pos.ne') fun x hx ↦ ?_
        let a : ℝ := u ⬝ᵥ (Q.toMatrix *ᵥ u)
        let b : ℝ := u ⬝ᵥ (Q.toMatrix *ᵥ x + c)
        refine ⟨-(b / a), ?_, ?_⟩
        · have hsym : (Q.toMatrix *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (Q.toMatrix *ᵥ x) := by
            rw [mulVec_dotProduct_eq, Q.transpose_toMatrix]
          have hsym_u : (Q.toMatrix *ᵥ u) ⬝ᵥ u = a := by
            rw [mulVec_dotProduct_eq, Q.transpose_toMatrix]
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hsym, hsym_u]
          have hb_eq : b = u ⬝ᵥ (Q.toMatrix *ᵥ x) + u ⬝ᵥ c := dotProduct_add u _ _
          rw [hb_eq]; dsimp only [a]; field_simp [hqu_pos.ne']; ring
        · rw [qpObj_add_smul]
          change qpObj Q c x + (-(b / a)) * b + (1 / 2 : ℝ) * (-(b / a)) ^ 2 * a ≤ qpObj Q c x
          have hval : (-(b / a)) * b + (1 / 2 : ℝ) * (-(b / a)) ^ 2 * a =
              -(b ^ 2 / (2 * a)) := by dsimp only [a]; field_simp [hqu_pos.ne']; ring
          have hnn : 0 ≤ b ^ 2 / (2 * a) := div_nonneg (sq_nonneg b) (by linarith)
          linarith
    · obtain ⟨_, _, v, _, _, _, _, _, hdecomp⟩ := exists_minimalFace_reps_qpFeasible_decomp hne
      let K := convexHull ℝ (Set.range v)
      have hK_comp : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ
      have hC_closed : IsClosed C :=
        (show C = qpFeasible G 0 H 0 by ext d; simp [C]) ▸ isClosed_qpFeasible G 0 H 0
      let μ : ℝ := sInf ((qpObj Q c) '' F)
      have hμ_le (x : n → ℝ) (hx : x ∈ F) : μ ≤ qpObj Q c x := csInf_le hbdd ⟨x, hx, rfl⟩
      have hex_seq (j : ℕ) : ∃ x ∈ F, qpObj Q c x < μ + 1 / (j + 1 : ℝ) := by
        obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image (qpObj Q c))
          (by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (j : ℝ) + 1)] :
            μ < μ + 1 / ((j : ℝ) + 1))
        exact ⟨x, hx, hlt⟩
      choose x_seq hx_seq_mem hx_seq_lt using hex_seq
      have hsplit (j : ℕ) : ∃ y ∈ K, ∃ r ∈ C, y + r = x_seq j := by
        have hx : x_seq j ∈ qpFeasible G g H h := hx_seq_mem j; rwa [hdecomp] at hx
      choose y_seq hy_seq_mem r_seq hr_seq_mem hxyr_eq using hsplit
      obtain ⟨y_star, hy_star, φ, hφ_mono, hy_tend⟩ := hK_comp.tendsto_subseq hy_seq_mem
      by_cases hr_bdd : ∃ B : ℝ, ∀ j : ℕ, ‖r_seq (φ j)‖ ≤ B
      · obtain ⟨B, hB⟩ := hr_bdd
        obtain ⟨r_star, _, ψ, hψ_mono, hr_tend⟩ :=
          (isCompact_closedBall (0 : n → ℝ) B).tendsto_subseq
            (fun j ↦ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hB j))
        have hr_star_C : r_star ∈ C :=
          hC_closed.mem_of_tendsto hr_tend (Filter.Eventually.of_forall fun j ↦ hr_seq_mem _)
        have hmem_star : y_star + r_star ∈ qpFeasible G g H h := by
          rw [hdecomp]; exact ⟨y_star, hy_star, r_star, hr_star_C, rfl⟩
        have hxy_tend : Filter.Tendsto (fun j ↦ x_seq (φ (ψ j))) Filter.atTop
            (nhds (y_star + r_star)) := by
          have heq : (fun j ↦ x_seq (φ (ψ j))) =
              (fun j ↦ y_seq (φ (ψ j)) + r_seq (φ (ψ j))) := funext fun j ↦ (hxyr_eq _).symm
          rw [heq]; exact (hy_tend.comp hψ_mono.tendsto_atTop).add hr_tend
        have hobj_tend : Filter.Tendsto (fun j ↦ qpObj Q c (x_seq (φ (ψ j)))) Filter.atTop
            (nhds (qpObj Q c (y_star + r_star))) :=
          (continuous_qpObj Q c).continuousAt.tendsto.comp hxy_tend
        have hupper_tend : Filter.Tendsto
            (fun j : ℕ ↦ μ + 1 / ((φ (ψ j) : ℝ) + 1)) Filter.atTop (nhds μ) := by
          have hsub_tend : Filter.Tendsto (fun j : ℕ ↦ μ + 1 / ((j : ℝ) + 1)) Filter.atTop
              (nhds μ) := by
            simpa only [add_zero] using
              (tendsto_const_nhds (x := μ)).add tendsto_one_div_add_atTop_nhds_zero_nat
          exact hsub_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop
        have hobj_le_μ : qpObj Q c (y_star + r_star) ≤ μ :=
          le_of_tendsto_of_tendsto hobj_tend hupper_tend
            (Filter.Eventually.of_forall fun j ↦ (hx_seq_lt (φ (ψ j))).le)
        exact ⟨y_star + r_star, hmem_star, fun x hx ↦ hobj_le_μ.trans (hμ_le x hx)⟩
      · push Not at hr_bdd
        choose m_seq hm_seq using fun j : ℕ ↦ hr_bdd ((j : ℝ) + 1)
        have hm_pos (j : ℕ) : 0 < ‖r_seq (φ (m_seq j))‖ := by linarith [hm_seq j]
        let u_seq : ℕ → n → ℝ := fun j ↦ ‖r_seq (φ (m_seq j))‖⁻¹ • r_seq (φ (m_seq j))
        have hu_norm (j : ℕ) : ‖u_seq j‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hm_pos j)),
            inv_mul_cancel₀ (hm_pos j).ne']
        have hu_mem_C (j : ℕ) : u_seq j ∈ C :=
          smul_mem_qpRecession (inv_nonneg.mpr (hm_pos j).le) (hr_seq_mem _)
        obtain ⟨u_star, hu_sphere, χ, hχ_mono, hu_tend⟩ :=
          (isCompact_sphere (0 : n → ℝ) 1).tendsto_subseq
            (fun j ↦ mem_sphere_zero_iff_norm.mpr (hu_norm j))
        have hu_star_ne : u_star ≠ 0 := fun h0 ↦ by
          rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu_sphere; norm_num at hu_sphere
        have hu_star_C : u_star ∈ C :=
          hC_closed.mem_of_tendsto hu_tend (Filter.Eventually.of_forall fun j ↦ hu_mem_C _)
        obtain ⟨M_lb, hM_lb⟩ := id hbdd
        have hqu_nonneg : 0 ≤ u_star ⬝ᵥ (Q.toMatrix *ᵥ u_star) := by
          obtain ⟨x₀, hx₀⟩ := hne
          exact (quad_nonneg_of_forall_add_smul_bddBelow (Q := Q) (c := c) (x := x₀) (d := u_star)
            fun t ht ↦ hM_lb ⟨x₀ + t • u_star, add_smul_mem_qpFeasible hx₀ hu_star_C ht, rfl⟩).1
        have hqu_zero : u_star ⬝ᵥ (Q.toMatrix *ᵥ u_star) = 0 := by
          refine le_antisymm ?_ hqu_nonneg
          let idx : ℕ → ℕ := fun j ↦ φ (m_seq (χ j))
          let N : ℕ → ℝ := fun j ↦ ‖r_seq (idx j)‖
          have hN_ge (j : ℕ) : (j : ℝ) + 1 ≤ N j := by
            have h1 := (hm_seq (χ j)).le
            have h2 : (j : ℝ) ≤ (χ j : ℝ) := Nat.cast_le.mpr (hχ_mono.id_le j)
            dsimp only [N, idx]; linarith
          have hN_pos (j : ℕ) : 0 < N j := by linarith [hN_ge j]
          have hN_inv : Filter.Tendsto (fun j ↦ (N j)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono hN_ge
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          obtain ⟨By, hBy⟩ := hK_comp.isBounded.subset_closedBall (0 : n → ℝ)
          have hy_norm (j : ℕ) : ‖y_seq (idx j)‖ ≤ By := by
            simpa [dist_zero_right] using Metric.mem_closedBall.mp (hBy (hy_seq_mem _))
          let f_ratio : ℕ → ℝ := fun j ↦
            (1 / 2 : ℝ) * (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ u_seq (χ j))) +
              ((u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ y_seq (idx j) + c)) / N j +
                (qpObj Q c (y_seq (idx j)) - (μ + 1)) / (N j) ^ 2)
          have hf_nonpos (j : ℕ) : f_ratio j ≤ 0 := by
            have hr_eq : r_seq (idx j) = N j • u_seq (χ j) := by
              dsimp only [u_seq, N, idx]
              rw [smul_smul, mul_inv_cancel₀ (hm_pos (χ j)).ne', one_smul]
            have hobj_lt : qpObj Q c (y_seq (idx j) + N j • u_seq (χ j)) ≤ μ + 1 := by
              rw [← hr_eq, hxyr_eq (idx j)]
              have h1 : (1 : ℝ) / ((idx j : ℝ) + 1) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (idx j)]) (by positivity)
              linarith [hx_seq_lt (idx j)]
            rw [qpObj_add_smul] at hobj_lt
            have hsq_pos : 0 < (N j) ^ 2 := sq_pos_of_pos (hN_pos j)
            dsimp only [f_ratio]
            have hdiv_le : ((N j) ^ 2 * ((1 / 2 : ℝ) *
                (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ u_seq (χ j)))) +
                N j * (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ y_seq (idx j) + c)) +
                (qpObj Q c (y_seq (idx j)) - (μ + 1))) / (N j) ^ 2 ≤ 0 := by
              rw [div_le_iff₀ hsq_pos]; linarith
            have heq_f : (1 / 2 : ℝ) * (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ u_seq (χ j))) +
                ((u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ y_seq (idx j) + c)) / N j +
                  (qpObj Q c (y_seq (idx j)) - (μ + 1)) / (N j) ^ 2) =
                ((N j) ^ 2 * ((1 / 2 : ℝ) *
                  (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ u_seq (χ j)))) +
                  N j * (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ y_seq (idx j) + c)) +
                  (qpObj Q c (y_seq (idx j)) - (μ + 1))) / (N j) ^ 2 := by
              field_simp [hN_pos j |>.ne']; ring
            linarith
          have hq_tend : Filter.Tendsto
              (fun j : ℕ ↦ (1 / 2 : ℝ) * (u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ u_seq (χ j))))
              Filter.atTop (nhds ((1 / 2 : ℝ) * (u_star ⬝ᵥ (Q.toMatrix *ᵥ u_star)))) := by
            have h1 : ∀ w : n → ℝ, (1 / 2 : ℝ) * (w ⬝ᵥ (Q.toMatrix *ᵥ w)) = qpObj Q 0 w :=
              fun w ↦ by simp [qpObj_def]
            simp_rw [h1]; exact (continuous_qpObj Q 0).continuousAt.tendsto.comp hu_tend
          let B_lin : ℝ := (∑ a : n, ∑ b : n, |Q.toMatrix a b|) * max By 0 + ∑ a : n, |c a| + 1
          have hB_lin_pos : 0 < B_lin := by
            have : 0 ≤ ∑ a : n, ∑ b : n, |Q.toMatrix a b| :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            have : 0 ≤ ∑ a : n, |c a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            positivity
          have hlin_zero := tendsto_mul_inv_zero_of_bdd hB_lin_pos (fun j ↦ by
            have hu_le (a : n) : |u_seq (χ j) a| ≤ 1 := by
              simpa [hu_norm (χ j)] using norm_le_pi_norm (u_seq (χ j)) a
            have hy_le (b : n) : |y_seq (idx j) b| ≤ max By 0 :=
              (norm_le_pi_norm (y_seq (idx j)) b).trans ((hy_norm j).trans (le_max_left By 0))
            have hstep (a : n) : |u_seq (χ j) a * (Q.toMatrix *ᵥ y_seq (idx j) + c) a| ≤
                (∑ b : n, |Q.toMatrix a b|) * max By 0 + |c a| := by
              rw [abs_mul, Pi.add_apply, Matrix.mulVec, dotProduct]
              have hv1 := abs_add_le (∑ b : n, Q.toMatrix a b * y_seq (idx j) b) (c a)
              have hv2 := Finset.abs_sum_le_sum_abs (fun b ↦ Q.toMatrix a b * y_seq (idx j) b)
                Finset.univ
              have hv3 : ∑ b : n, |Q.toMatrix a b * y_seq (idx j) b| ≤
                  (∑ b : n, |Q.toMatrix a b|) * max By 0 := by
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun b _ ↦ ?_
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy_le b) (abs_nonneg _)
              calc |u_seq (χ j) a| * |∑ b : n, Q.toMatrix a b * y_seq (idx j) b + c a|
                _ ≤ 1 * ((∑ b : n, |Q.toMatrix a b|) * max By 0 + |c a|) :=
                    mul_le_mul (hu_le a) (by linarith) (abs_nonneg _) zero_le_one
                _ = _ := one_mul _
            calc |u_seq (χ j) ⬝ᵥ (Q.toMatrix *ᵥ y_seq (idx j) + c)|
              _ ≤ ∑ a : n, |u_seq (χ j) a * (Q.toMatrix *ᵥ y_seq (idx j) + c) a| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ a : n, ((∑ b : n, |Q.toMatrix a b|) * max By 0 + |c a|) :=
                  Finset.sum_le_sum fun a _ ↦ hstep a
              _ ≤ B_lin := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp only [B_lin]; linarith)
            hN_pos hN_inv
          obtain ⟨Bq, hBq⟩ := (hK_comp.image (continuous_qpObj Q c)).isBounded.subset_closedBall 0
          let B_c : ℝ := max Bq 0 + |μ + 1| + 1
          have hconst_zero := tendsto_mul_inv_zero_of_bdd
            (f := fun j ↦ qpObj Q c (y_seq (idx j)) - (μ + 1)) (by positivity : 0 < B_c)
            (fun j ↦ by
              have h1 : ‖qpObj Q c (y_seq (idx j))‖ ≤ Bq := by
                simpa [dist_zero_right] using Metric.mem_closedBall.mp
                  (hBq ⟨y_seq (idx j), hy_seq_mem _, rfl⟩)
              rw [Real.norm_eq_abs] at h1
              have h2 := abs_sub_le (qpObj Q c (y_seq (idx j))) 0 (μ + 1)
              rw [sub_zero, zero_sub, abs_neg] at h2
              dsimp only [B_c]; linarith [le_max_left Bq 0])
            (fun j ↦ sq_pos_of_pos (hN_pos j))
            (by simpa only [sq, mul_inv, mul_zero] using hN_inv.mul hN_inv)
          have hf_tend : Filter.Tendsto f_ratio Filter.atTop
              (nhds ((1 / 2 : ℝ) * (u_star ⬝ᵥ (Q.toMatrix *ᵥ u_star)))) := by
            simpa only [add_zero] using hq_tend.add (hlin_zero.add hconst_zero)
          linarith [le_of_tendsto_of_tendsto hf_tend tendsto_const_nhds
            (Filter.Eventually.of_forall hf_nonpos)]
        have hlin_u_star (x : n → ℝ) (hx : x ∈ F) : 0 ≤ u_star ⬝ᵥ (Q.toMatrix *ᵥ x + c) :=
          (quad_nonneg_of_forall_add_smul_bddBelow (Q := Q) (c := c) (x := x) (d := u_star)
            fun t ht ↦ hM_lb ⟨x + t • u_star, add_smul_mem_qpFeasible hx hu_star_C ht, rfl⟩).2
            hqu_zero
        have hnot_neg_C : -u_star ∉ C := fun hneg ↦ hline ⟨u_star, hu_star_ne, hu_star_C, hneg⟩
        have hpos_neg : ∃ i₀ : m, 0 < (Gᵀ *ᵥ (-u_star)) i₀ := by
          by_contra hall; push Not at hall
          apply hnot_neg_C; rw [mem_qpRecession_iff]
          exact ⟨hall, by rw [Matrix.mulVec_neg, hu_star_C.2, neg_zero]⟩
        obtain ⟨i₀, hi₀_pos⟩ := hpos_neg
        let facetF (i : m) : Set (n → ℝ) := {z ∈ F | (Gᵀ *ᵥ z) i = g i}
        let I_prop : Finset m := Finset.univ.filter fun i : m ↦ ∃ z ∈ F, (Gᵀ *ᵥ z) i < g i
        have hi₀_prop : i₀ ∈ I_prop := by
          obtain ⟨x₀, hx₀⟩ := hne
          have hx₀u : x₀ + u_star ∈ F := by
            simpa only [one_smul] using add_smul_mem_qpFeasible hx₀ hu_star_C zero_le_one
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, x₀ + u_star, hx₀u, ?_⟩
          rw [Matrix.mulVec_add, Pi.add_apply]
          have h1 := hx₀.1 i₀
          have h2 : (Gᵀ *ᵥ (-u_star)) i₀ = -((Gᵀ *ᵥ u_star) i₀) := by
            rw [Matrix.mulVec_neg, Pi.neg_apply]
          linarith
        have hfacet_min (i : m) (hi : i ∈ I_prop) (hne_fi : (facetF i).Nonempty) :
            ∃ x_i ∈ facetF i, IsMinOn (qpObj Q c) (facetF i) x_i := by
          let H_i : Matrix n (p ⊕ Unit) ℝ := Matrix.fromCols H (Matrix.of fun r (_ : Unit) ↦ G r i)
          let h_i : p ⊕ Unit → ℝ := Sum.elim h (fun _ : Unit ↦ g i)
          have hFi_eq : qpFeasible G g H_i h_i = facetF i :=
            qpFeasible_add_eq G g H h (fun r ↦ G r i) (g i)
          obtain ⟨z_strict, hz_strict_F, hz_strict_lt⟩ := (Finset.mem_filter.mp hi).2
          obtain ⟨z₀, hz₀_fi⟩ := id hne_fi
          have hdotG (w : n → ℝ) : (fun r ↦ G r i) ⬝ᵥ w = (Gᵀ *ᵥ w) i := by
            simp [dotProduct, Matrix.mulVec]
          have hdim_i : Module.finrank ℝ (affineSpan ℝ (facetF i)).direction < k := by
            refine lt_of_lt_of_le
              (finrank_direction_affineSpan_lt_of_dotProduct_eq (fun _ hz ↦ hz.1)
                hz₀_fi hz_strict_F (u := fun r ↦ G r i)
                (fun y hy ↦ by rw [dotProduct_sub, hdotG, hdotG, hy.2, hz₀_fi.2, sub_self])
                (by rw [dotProduct_sub, hdotG, hdotG, hz₀_fi.2]; linarith)) hdim
          have hne_i' : (qpFeasible G g H_i h_i).Nonempty := by rw [hFi_eq]; exact hne_fi
          have hdim_i' : Module.finrank ℝ (affineSpan ℝ (qpFeasible G g H_i h_i)).direction < k :=
            by rwa [hFi_eq]
          have hbdd_i' : BddBelow ((qpObj Q c) '' qpFeasible G g H_i h_i) :=
            BddBelow.mono (Set.image_mono fun _ hz ↦ (hFi_eq ▸ hz).1) (by exact hbdd)
          rw [← hFi_eq]; exact ih _ hdim_i' hne_i' hbdd_i' le_rfl
        have hreduce (x : n → ℝ) (hx : x ∈ F) :
            ∃ i ∈ I_prop, ∃ z ∈ facetF i, qpObj Q c z ≤ qpObj Q c x := by
          by_cases hex_eq : ∃ i ∈ I_prop, (Gᵀ *ᵥ x) i = g i
          · obtain ⟨i, hi, hxi⟩ := hex_eq; exact ⟨i, hi, x, ⟨hx, hxi⟩, le_rfl⟩
          · push Not at hex_eq
            have hdG_act : ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ (-u_star)) i = 0 := by
              intro i hi
              have hi_not_prop : i ∉ I_prop := fun hip ↦ hex_eq i hip (mem_activeIneq_iff.mp hi)
              have hall_eq : ∀ z ∈ F, (Gᵀ *ᵥ z) i = g i := fun z hz ↦ by_contra fun hne_g ↦
                hi_not_prop (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ i, z, hz, lt_of_le_of_ne (hz.1 i) hne_g⟩)
              have hx_plus := hall_eq (x + u_star)
                (by simpa only [one_smul] using add_smul_mem_qpFeasible hx hu_star_C zero_le_one)
              rw [Matrix.mulVec_add, Pi.add_apply, mem_activeIneq_iff.mp hi] at hx_plus
              have hneg_i : (Gᵀ *ᵥ (-u_star)) i = -((Gᵀ *ᵥ u_star) i) := by
                rw [Matrix.mulVec_neg, Pi.neg_apply]
              linarith
            have hdH : Hᵀ *ᵥ (-u_star) = 0 := by rw [Matrix.mulVec_neg, hu_star_C.2, neg_zero]
            obtain ⟨t, ht, hz_mem, hss⟩ :=
              exists_pos_ray_ssubset_activeIneq hx hdG_act hdH ⟨i₀, hi₀_pos⟩
            obtain ⟨i_new, hi_new_z, hi_new_x⟩ := Set.exists_of_ssubset hss
            have hi_new_prop : i_new ∈ I_prop :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i_new, x, hx,
                lt_of_le_of_ne (hx.1 i_new) (mt mem_activeIneq_iff.mpr hi_new_x)⟩
            refine ⟨i_new, hi_new_prop, x + t • (-u_star),
              ⟨hz_mem, mem_activeIneq_iff.mp hi_new_z⟩, ?_⟩
            have hstep : x + t • (-u_star) = x + (-t) • u_star := by module
            rw [hstep, qpObj_add_smul, hqu_zero]
            have hlin_nn : 0 ≤ u_star ⬝ᵥ (Q.toMatrix *ᵥ x + c) := hlin_u_star x hx
            nlinarith
        let J_act : Finset m := I_prop.filter fun i : m ↦ (facetF i).Nonempty
        obtain ⟨x₀, hx₀⟩ := hne
        obtain ⟨i_w, hi_w_prop, z_w, hz_w_mem, _⟩ := hreduce x₀ hx₀
        have hJ_ne : J_act.Nonempty := ⟨i_w, Finset.mem_filter.mpr ⟨hi_w_prop, z_w, hz_w_mem⟩⟩
        have hmin_J (i : m) (hi : i ∈ J_act) :
            ∃ x_i ∈ facetF i, IsMinOn (qpObj Q c) (facetF i) x_i :=
          hfacet_min i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
        choose x_rep hx_rep_mem hx_rep_min using hmin_J
        obtain ⟨i_best, hi_best_J, hi_best_le⟩ := J_act.exists_min_image
          (fun i ↦ if hi : i ∈ J_act then qpObj Q c (x_rep i hi) else 0) hJ_ne
        refine ⟨x_rep i_best hi_best_J, (hx_rep_mem i_best hi_best_J).1, fun x hx ↦ ?_⟩
        obtain ⟨i, hi_prop, z, hz_mem, hzx⟩ := hreduce x hx
        have hi_J : i ∈ J_act := Finset.mem_filter.mpr ⟨hi_prop, z, hz_mem⟩
        have h1 := hi_best_le i hi_J
        simp only [hi_best_J, hi_J, ↓reduceDIte] at h1
        exact h1.trans ((hx_rep_min i hi_J hz_mem).trans hzx)

/-- **Frank–Wolfe quadratic attainment (`\cite{FW1956}`)**: if `qpFeasible G g H h` is nonempty
and `qpObj Q c` is bounded below on `qpFeasible G g H h`, then `qpObj Q c` attains its minimum on
`qpFeasible G g H h`. -/
theorem exists_isMinOn_qpObj_of_bddBelow {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty)
    (hbdd : BddBelow ((qpObj Q c) '' qpFeasible G g H h)) :
    ∃ x ∈ qpFeasible G g H h, IsMinOn (qpObj Q c) (qpFeasible G g H h) x :=
  exists_isMinOn_qpObj_of_finrank_le _ hne hbdd le_rfl

private lemma isMinOn_symmOuter_of_mem_activeFace {n m p : Type*} [Fintype n] [Finite m]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x y : n → ℝ} (hx : x ∈ qpFeasible G g H h) (hy : y ∈ activeFace G g H h x)
    (hmin : IsMinOn (rltObj Q c) (rltFeasible G g H h) (x, symmOuter x)) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h) (y, symmOuter y) := by
  classical
  let _ := Fintype.ofFinite m
  by_cases hyx : y = x
  · rwa [hyx]
  · let d : n → ℝ := y - x
    let D : Matrix.SymmFrobenius n := 2 • symmCross x d + symmOuter d
    have hy_eq : x + d = y := add_sub_cancel x y
    have hY_eq : symmOuter x + D = symmOuter y := by
      rw [← hy_eq, symmOuter_add]; dsimp only [D]; abel
    have hdH : Hᵀ *ᵥ d = 0 := by rw [Matrix.mulVec_sub, hy.1.2, hx.2, sub_self]
    have hDH : Hᵀ * D.toMatrix = Matrix.vecMulVec h d := by
      have h_outer (z : n → ℝ) (hz : Hᵀ *ᵥ z = h) :
          Hᵀ * (symmOuter z).toMatrix = Matrix.vecMulVec h z := by
        ext k b; have hk := congrFun hz k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix_symmOuter_apply,
          Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] at hk ⊢
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hk]
      have hD_sub : D = symmOuter y - symmOuter x := eq_sub_of_add_eq' hY_eq
      rw [hD_sub, map_sub, Matrix.mul_sub, h_outer y hy.1.2, h_outer x hx.2]
      ext k b; simp [Matrix.vecMulVec_apply, d, mul_sub]
    have hq_lin_eq : rltQuadLin G g d D =
        rltQuadMat G g y (symmOuter y) - rltQuadMat G g x (symmOuter x) := by
      have h1 : rltQuadMat G g x (symmOuter x) + rltQuadLin G g d D =
          rltQuadMat G g y (symmOuter y) := by
        simpa only [one_smul, hy_eq, hY_eq] using
          (rltQuadMat_add_smul G g x d (symmOuter x) D 1).symm
      exact eq_sub_of_add_eq' h1
    have hq_act : ∀ i j : m, i ∈ activeIneq G g x ∨ j ∈ activeIneq G g x →
        rltQuadLin G g d D i j = 0 := by
      intro i j hij
      rw [hq_lin_eq, Matrix.sub_apply, rltQuadMat_symmOuter, rltQuadMat_symmOuter,
        Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply,
        Pi.sub_apply, Pi.sub_apply]
      rcases hij with hi | hj
      · rw [mem_activeIneq_iff.mp hi, hy.2 i hi]; ring
      · rw [mem_activeIneq_iff.mp hj, hy.2 j hj]; ring
    let S₁ : ℝ := ∑ i : m, |(Gᵀ *ᵥ d) i| / (g i - (Gᵀ *ᵥ x) i)
    let S₂ : ℝ := ∑ i : m, ∑ j : m,
      |rltQuadLin G g d D i j| / rltQuadMat G g x (symmOuter x) i j
    have hS₁_nn : 0 ≤ S₁ :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hx.1 i))
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (abs_nonneg _) ((mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hx)).2.2.2 i j)
    let ε : ℝ := (1 + S₁ + S₂)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
    have hscale {num den : ℝ} (hnum : 0 ≤ num) (hden : 0 < den)
        (hdiv : num / den ≤ S₁ + S₂) (s : ℝ) (hs : |s| ≤ ε) : |s * num| ≤ den := by
      have hle : num ≤ (S₁ + S₂) * den := (div_le_iff₀ hden).mp hdiv
      have habs : |s * num| ≤ ε * num := by
        rw [abs_mul, abs_of_nonneg hnum]; exact mul_le_mul_of_nonneg_right hs hnum
      have hbound : ε * num ≤ den := by
        dsimp only [ε]; rw [inv_mul_le_iff₀ (by linarith)]; nlinarith
      exact habs.trans hbound
    have hpert (s : ℝ) (hs : |s| ≤ ε) :
        (x + s • d, symmOuter x + s • D) ∈ rltFeasible G g H h := by
      rw [mem_rltFeasible_iff]
      refine ⟨fun i ↦ ?_,
        by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.2, hdH, smul_zero, add_zero], ?_,
        fun i j ↦ ?_⟩
      · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases (sub_nonneg.mpr (hx.1 i)).eq_or_lt with hi | hi
        · have hgi : (Gᵀ *ᵥ x) i = g i := by linarith
          have hdi : (Gᵀ *ᵥ d) i = 0 := by
            rw [Matrix.mulVec_sub, Pi.sub_apply, hy.2 i (mem_activeIneq_iff.mpr hgi), hgi,
              sub_self]
          rw [hdi, mul_zero, add_zero]; exact hx.1 i
        · have h1 := Finset.single_le_sum (f := fun j : m ↦ |(Gᵀ *ᵥ d) j| / (g j - (Gᵀ *ᵥ x) j))
            (fun j _ ↦ div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hx.1 j))) (Finset.mem_univ i)
          have hdiv : |(Gᵀ *ᵥ d) i| / (g i - (Gᵀ *ᵥ x) i) ≤ S₁ + S₂ := by dsimp only [S₁]; linarith
          have h_ub := hscale (abs_nonneg _) hi hdiv s hs
          rw [abs_mul, abs_abs, ← abs_mul] at h_ub; linarith [le_abs_self (s * (Gᵀ *ᵥ d) i)]
      · obtain ⟨_, _, hHX₀, _⟩ := mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hx)
        dsimp only; rw [map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, hHX₀, hDH]
        ext k b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · dsimp only; rw [rltQuadMat_add_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i ∈ activeIneq G g x ∨ j ∈ activeIneq G g x
        · rw [hq_act i j hij, mul_zero, add_zero]
          exact (mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hx)).2.2.2 i j
        · push Not at hij
          have hi_lt : (Gᵀ *ᵥ x) i < g i :=
            lt_of_le_of_ne (hx.1 i) (mt mem_activeIneq_iff.mpr hij.1)
          have hj_lt : (Gᵀ *ᵥ x) j < g j :=
            lt_of_le_of_ne (hx.1 j) (mt mem_activeIneq_iff.mpr hij.2)
          have hq_pos : 0 < rltQuadMat G g x (symmOuter x) i j := by
            rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply]
            exact mul_pos (sub_pos.mpr hi_lt) (sub_pos.mpr hj_lt)
          have hdiv : |rltQuadLin G g d D i j| / rltQuadMat G g x (symmOuter x) i j ≤ S₁ + S₂ := by
            let term (a b : m) : ℝ :=
              |rltQuadLin G g d D a b| / rltQuadMat G g x (symmOuter x) a b
            have hterm_nn (a b : m) : 0 ≤ term a b := div_nonneg (abs_nonneg _)
              ((mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hx)).2.2.2 a b)
            have h1 : term i j ≤ ∑ a : m, ∑ b : m, term a b :=
              (Finset.single_le_sum (f := term i) (fun b _ ↦ hterm_nn i b)
                (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b : m, term a b)
                  (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nn a b) (Finset.mem_univ i))
            change term i j ≤ S₁ + S₂; dsimp only [S₂, term] at h1 ⊢; linarith
          have h_neg := neg_abs_le (s * rltQuadLin G g d D i j)
          have h_ub := hscale (abs_nonneg _) hq_pos hdiv s hs
          rw [abs_mul, abs_abs, ← abs_mul] at h_ub; linarith
    have hle1 : rltObj Q c (x, symmOuter x) ≤ rltObj Q c ((x, symmOuter x) + ε • (d, D)) :=
      hmin (hpert ε (abs_of_pos hε_pos).le)
    have hle2 : rltObj Q c (x, symmOuter x) ≤ rltObj Q c ((x, symmOuter x) + (-ε) • (d, D)) :=
      hmin (hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
    rw [rltObj_add, rltObj_smul] at hle1 hle2
    have hdD_zero : rltObj Q c (d, D) = 0 := by nlinarith
    have hpair : (y, symmOuter y) = (x, symmOuter x) + (d, D) := Prod.ext hy_eq.symm hY_eq.symm
    intro z hz; change rltObj Q c (y, symmOuter y) ≤ rltObj Q c z
    rw [hpair, rltObj_add, hdD_zero, add_zero]; exact hmin hz
/-- **Proposition 5.1**: for nonempty `qpFeasible G g H h` and finite
`qpOptVal Q c G g H h`, the RLT relaxation is exact (`rltOptVal = qpOptVal`) if and only if there
exists `v` on a minimal face `F₀` of `qpFeasible G g H h` such that `(v, symmOuter v)` minimizes
`rltObj Q c` on `rltFeasible G g H h`; moreover, in that case every point `x ∈ F₀` minimizes
`qpObj Q c` on `qpFeasible G g H h`. -/
theorem rltOptVal_eq_qpOptVal_iff_exists_minimalFace_isMinOn
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty)
    (hfin : qpOptVal Q c G g H h ≠ ⊤ ∧ qpOptVal Q c G g H h ≠ ⊥) :
    (rltOptVal Q c G g H h = qpOptVal Q c G g H h ↔
      ∃ F₀, IsMinimalFace (qpFeasible G g H h) F₀ ∧
        ∃ v ∈ F₀, IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v)) ∧
    (rltOptVal Q c G g H h = qpOptVal Q c G g H h →
      ∀ F₀, IsMinimalFace (qpFeasible G g H h) F₀ →
        (∃ v ∈ F₀, IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v)) →
        ∀ x ∈ F₀, IsMinOn (qpObj Q c) (qpFeasible G g H h) x) := by
  have hbdd : BddBelow ((qpObj Q c) '' qpFeasible G g H h) :=
    ((qpOptVal_ne_top_and_ne_bot_iff Q c G g H h).mp hfin).2
  refine ⟨⟨fun hexact ↦ ?_, ?_⟩, fun hexact F₀ hF₀ ⟨v, hv, hv_min⟩ x hx ↦ ?_⟩
  · obtain ⟨x_hat, hx_hat, hmin_hat⟩ := exists_isMinOn_qpObj_of_bddBelow hne hbdd
    have hx_hat_rlt : IsMinOn (rltObj Q c) (rltFeasible G g H h) (x_hat, symmOuter x_hat) := by
      rw [isMinOn_iff_rltObj_eq_rltOptVal (symmOuter_mem_rltFeasible hx_hat),
        rltObj_symmOuter, (isMinOn_iff_qpObj_eq_qpOptVal hx_hat).mp hmin_hat, hexact]
    obtain ⟨F₀, hF₀, hF₀_sub⟩ :=
      exists_isMinimalFace_subset_of_isFace (isFace_activeFace hx_hat)
    obtain ⟨v, hv⟩ := hF₀.isFace.nonempty
    exact ⟨F₀, hF₀, v, hv, isMinOn_symmOuter_of_mem_activeFace hx_hat (hF₀_sub hv) hx_hat_rlt⟩
  · rintro ⟨F₀, hF₀, v, hv, hv_min⟩
    have hv_qp := hF₀.isFace.subset hv
    refine le_antisymm (rltOptVal_le_qpOptVal Q c G g H h) ?_
    rw [← (isMinOn_iff_rltObj_eq_rltOptVal (symmOuter_mem_rltFeasible hv_qp)).mp hv_min,
      rltObj_symmOuter]
    exact qpOptVal_le_of_mem hv_qp
  · have hv_qp := hF₀.isFace.subset hv; have hx_qp := hF₀.isFace.subset hx
    have hx_act : x ∈ activeFace G g H h v := ⟨hx_qp, fun i hi ↦ by
      have hx_ker : Gᵀ *ᵥ (x - v) = 0 ∧ Hᵀ *ᵥ (x - v) = 0 := by
        rwa [minimalFace_eq_vadd_ker hF₀ hv] at hx
      have h0 := congrFun hx_ker.1 i
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, mem_activeIneq_iff.mp hi] at h0
      linarith⟩
    have hx_min_rlt := isMinOn_symmOuter_of_mem_activeFace hv_qp hx_act hv_min
    rw [isMinOn_iff_qpObj_eq_qpOptVal hx_qp, ← rltObj_symmOuter,
      (isMinOn_iff_rltObj_eq_rltOptVal (symmOuter_mem_rltFeasible hx_qp)).mp hx_min_rlt, hexact]
end FrankWolfeAndExactness
end Papers.arxiv_2303_15073
