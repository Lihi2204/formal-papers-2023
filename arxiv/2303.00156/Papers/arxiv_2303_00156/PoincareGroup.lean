module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v4), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2303_00156.SpinorCovering

import Mathlib.Tactic.FinCases

/-!
# Connected Components, Poincaré Group, and Boost Generators

Formalizes the four connected components of the full Lorentz group $L$, the Poincaré group
$\mathscr{P} = \mathbb{R}^4 \rtimes L$, the inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ group
$\mathbb{R}^4 \rtimes \mathrm{SL}(2, \mathbb{C})$ and its surjective covering onto
$\mathscr{P}_+^\uparrow$, and the physical Lorentz boost, rapidity, and rotation generators from
Section 2 and Appendix A (Eq. `e.lz.1`) of Adrian P. C. Lim, *An unitary representation of
inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$*
(`arXiv:2303.00156v4`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00156

open scoped Matrix

/-! ### Four Connected Components of `LorentzGroup4` -/

private theorem isClopen_pos {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : IsClopen { x | 0 < f x } := by
  have hc : { x | 0 < f x }ᶜ = { x | f x < 0 } := by
    ext x; change ¬ 0 < f x ↔ f x < 0; rw [not_lt]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hne x), le_of_lt⟩
  exact ⟨isOpen_compl_iff.mp (hc ▸ isOpen_Iio.preimage hf), isOpen_Ioi.preimage hf⟩

/-- Component-indexing map assigning to $\Lambda \in L$ its orientation and time-orientation signs
`((det Λ > 0), ((Λ e₀)⁰ > 0)) : Bool × Bool`. -/
noncomputable def lorentzComponentSign (Λ : LorentzGroup4) : Bool × Bool :=
  (decide (0 < (lorentzToMatrix Λ).det), decide (0 < (Λ : Spacetime → Spacetime) e₀ 0))

/-- Each of the four connected components of `LorentzGroup4`, indexed by `Bool × Bool`. -/
noncomputable def lorentzComponent (s : Bool × Bool) : Set LorentzGroup4 :=
  lorentzComponentSign ⁻¹' {s}

theorem mem_lorentzComponent_iff (s : Bool × Bool) (Λ : LorentzGroup4) :
    Λ ∈ lorentzComponent s ↔
      decide (0 < (lorentzToMatrix Λ).det) = s.1 ∧
        decide (0 < (Λ : Spacetime → Spacetime) e₀ 0) = s.2 := by
  rcases s with ⟨b₁, b₂⟩
  simp only [lorentzComponent, lorentzComponentSign, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.mk.injEq]

theorem isClopen_lorentzComponent (s : Bool × Bool) : IsClopen (lorentzComponent s) := by
  let S₁ : Set LorentzGroup4 := { Λ | 0 < (lorentzToMatrix Λ).det }
  let S₂ : Set LorentzGroup4 := { Λ | 0 < (Λ : Spacetime → Spacetime) e₀ 0 }
  have hc1 : IsClopen S₁ := isClopen_pos continuous_lorentzToMatrix.matrix_det
    (fun Λ h0 ↦ by have := det_lorentzToMatrix_sq Λ; nlinarith)
  have hc2 : IsClopen S₂ := isClopen_pos
    (by rw [show (fun Λ : LorentzGroup4 ↦ (Λ : Spacetime → Spacetime) e₀ 0) =
          fun Λ ↦ lorentzToMatrix Λ 0 0 from funext fun Λ ↦ by
            rw [e₀_def]; exact (lorentzToMatrix_apply Λ 0 0).symm]
        exact continuous_lorentzToMatrix.matrix_elem 0 0) time_entry_ne_zero
  rcases s with ⟨b₁, b₂⟩
  have hb1 : IsClopen (if b₁ then S₁ else S₁ᶜ) := by cases b₁ <;> [exact hc1.compl; exact hc1]
  have hb2 : IsClopen (if b₂ then S₂ else S₂ᶜ) := by cases b₂ <;> [exact hc2.compl; exact hc2]
  have heq : lorentzComponent (b₁, b₂) =
      (if b₁ then S₁ else S₁ᶜ) ∩ (if b₂ then S₂ else S₂ᶜ) := by
    ext Λ; rw [mem_lorentzComponent_iff, Set.mem_inter_iff]
    cases b₁ <;> cases b₂ <;>
      simp only [ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> rfl
  exact heq ▸ hb1.inter hb2

theorem restrictedLorentzGroup4_eq_lorentzComponent :
    (RestrictedLorentzGroup4 : Set LorentzGroup4) = lorentzComponent (true, true) := by
  ext Λ
  rw [SetLike.mem_coe, mem_restrictedLorentzGroup4_iff, mem_lorentzComponent_iff,
    ← det_lorentzToMatrix]
  simp only [decide_eq_true_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  rcases sq_eq_one_iff.mp (det_lorentzToMatrix_sq Λ) with h | h <;> linarith

/-- The restricted Lorentz group $L_+^\uparrow$ is the connected component of the identity in
`LorentzGroup4`. -/
theorem restrictedLorentzGroup4_eq_connectedComponent_one :
    (RestrictedLorentzGroup4 : Set LorentzGroup4) = connectedComponent (1 : LorentzGroup4) :=
  Set.Subset.antisymm
    (isConnected_restrictedLorentzGroup4.isPreconnected.subset_connectedComponent
      RestrictedLorentzGroup4.one_mem)
    (restrictedLorentzGroup4_eq_lorentzComponent ▸
      (isClopen_lorentzComponent (true, true)).connectedComponent_subset
        (restrictedLorentzGroup4_eq_lorentzComponent ▸ RestrictedLorentzGroup4.one_mem))

private theorem isLorentzMatrix_diag_pm {d₀ d₁ : ℝ} (h₀ : d₀ ^ 2 = 1) (h₁ : d₁ ^ 2 = 1) :
    IsLorentzMatrix (Matrix.diagonal ![d₀, d₁, 1, 1]) := by
  rw [isLorentzMatrix_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiEta_def, ← sq, h₀, h₁]

/-- Canonical coset representatives $\mathrm{diag}(\pm 1, \pm 1, 1, 1)$ for the four connected
components of `LorentzGroup4`. -/
noncomputable def lorentzComponentRep (s : Bool × Bool) : LorentzGroup4 :=
  lorentzOfMatrix
    (Matrix.diagonal ![if s.2 then 1 else -1, if s.1 == s.2 then 1 else -1, 1, 1])
    (isLorentzMatrix_diag_pm (by cases s.2 <;> norm_num)
      (by cases s.1 <;> cases s.2 <;> norm_num))

private theorem lorentzComponentRep_det (s : Bool × Bool) :
    (lorentzToMatrix (lorentzComponentRep s)).det = if s.1 then 1 else -1 := by
  rw [lorentzComponentRep, lorentzToMatrix_lorentzOfMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  rcases s with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> norm_num

private theorem lorentzComponentRep_mul_time (s : Bool × Bool) (Λ : LorentzGroup4) :
    ((lorentzComponentRep s * Λ : LorentzGroup4) : Spacetime → Spacetime) e₀ 0 =
      (if s.2 then 1 else -1) * (Λ : Spacetime → Spacetime) e₀ 0 := by
  change (lorentzComponentRep s : Spacetime ≃L[ℝ] Spacetime)
    ((Λ : Spacetime ≃L[ℝ] Spacetime) e₀) 0 = _
  rw [lorentzComponentRep, lorentzOfMatrix_apply, Matrix.mulVec_diagonal]; simp

theorem lorentzComponentRep_mem (s : Bool × Bool) :
    lorentzComponentRep s ∈ lorentzComponent s := by
  rw [mem_lorentzComponent_iff, lorentzComponentRep_det]
  have ht := lorentzComponentRep_mul_time s 1
  simp only [mul_one, lorentzGroup4_one_apply, e₀_apply, ↓reduceIte] at ht
  rw [ht]; rcases s with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

theorem lorentzComponent_nonempty (s : Bool × Bool) : (lorentzComponent s).Nonempty :=
  ⟨lorentzComponentRep s, lorentzComponentRep_mem s⟩

theorem isConnected_lorentzComponent (s : Bool × Bool) : IsConnected (lorentzComponent s) := by
  have himg : (fun Λ ↦ lorentzComponentRep s * Λ) ''
      (RestrictedLorentzGroup4 : Set LorentzGroup4) = lorentzComponent s := by
    have hsq : lorentzComponentRep s * lorentzComponentRep s = 1 := by
      apply lorentzToMatrix_injective
      rw [lorentzToMatrix_mul, lorentzToMatrix_one, lorentzComponentRep,
        lorentzToMatrix_lorentzOfMatrix, Matrix.diagonal_mul_diagonal]
      ext i j; rcases s with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> simp
    have hsign (Λ : LorentzGroup4) :
        Λ ∈ (RestrictedLorentzGroup4 : Set LorentzGroup4) ↔
          lorentzComponentRep s * Λ ∈ lorentzComponent s := by
      rw [restrictedLorentzGroup4_eq_lorentzComponent, mem_lorentzComponent_iff,
        mem_lorentzComponent_iff, lorentzToMatrix_mul, Matrix.det_mul, lorentzComponentRep_det,
        lorentzComponentRep_mul_time]
      have hd_ne : (lorentzToMatrix Λ).det < 0 ∨ 0 < (lorentzToMatrix Λ).det := by
        rcases sq_eq_one_iff.mp (det_lorentzToMatrix_sq Λ) with h | h <;>
          [right; left] <;> linarith
      have ht_ne := lt_or_gt_of_ne (time_entry_ne_zero Λ)
      rcases s with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;>
        simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul,
          decide_eq_true_eq, decide_eq_false_iff_not, not_lt, neg_pos]
      · rcases hd_ne with h | h <;> rcases ht_ne with h' | h' <;>
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      · rcases hd_ne with h | h <;>
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
      · rcases ht_ne with h | h <;>
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    ext X; refine ⟨by rintro ⟨Λ, hΛ, rfl⟩; exact (hsign Λ).mp hΛ, fun hX ↦ ?_⟩
    refine ⟨lorentzComponentRep s * X, ?_, by dsimp; rw [← mul_assoc, hsq, one_mul]⟩
    rwa [hsign, ← mul_assoc, hsq, one_mul]
  exact himg ▸ isConnected_restrictedLorentzGroup4.image _
    (continuous_const.mul continuous_id).continuousOn

theorem lorentzComponent_eq_connectedComponent (s : Bool × Bool) :
    lorentzComponent s = connectedComponent (lorentzComponentRep s) :=
  Set.Subset.antisymm
    ((isConnected_lorentzComponent s).isPreconnected.subset_connectedComponent
      (lorentzComponentRep_mem s))
    ((isClopen_lorentzComponent s).connectedComponent_subset (lorentzComponentRep_mem s))

theorem iUnion_lorentzComponent : (⋃ s : Bool × Bool, lorentzComponent s) = Set.univ := by
  ext Λ; simp [lorentzComponent]

theorem pairwise_disjoint_lorentzComponent :
    Pairwise (Function.onFun Disjoint lorentzComponent) := by
  intro s₁ s₂ hne; change Disjoint (lorentzComponent s₁) (lorentzComponent s₂)
  rw [Set.disjoint_left]; intro Λ h1 h2; exact hne (h1.symm.trans h2)

/-! ### Poincaré Group and Inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ -/

/-- Action of `LorentzGroup4` by automorphisms on the multiplicative translation group
`Multiplicative Spacetime`. -/
noncomputable def lorentzMulAut : LorentzGroup4 →* MulAut (Multiplicative Spacetime) where
  toFun Λ := AddEquiv.toMultiplicative (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearEquiv.toAddEquiv
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp] theorem lorentzMulAut_apply_ofAdd (Λ : LorentzGroup4) (a : Spacetime) :
    lorentzMulAut Λ (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((Λ : Spacetime ≃L[ℝ] Spacetime) a) := by rfl
@[simp] theorem toAdd_lorentzMulAut (Λ : LorentzGroup4) (x : Multiplicative Spacetime) :
    Multiplicative.toAdd (lorentzMulAut Λ x) =
      (Λ : Spacetime ≃L[ℝ] Spacetime) (Multiplicative.toAdd x) := by rfl

/-- The Poincaré group $\mathscr{P} = \mathbb{R}^4 \rtimes L$. -/
abbrev PoincareGroup := Multiplicative Spacetime ⋊[lorentzMulAut] LorentzGroup4

/-- Action of $\mathrm{SL}(2, \mathbb{C})$ on `Multiplicative Spacetime` via `spinorToLorentz`. -/
noncomputable def sl2MulAut :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* MulAut (Multiplicative Spacetime) :=
  lorentzMulAut.comp (RestrictedLorentzGroup4.subtype.comp spinorToLorentz)

@[simp] theorem sl2MulAut_apply_ofAdd (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Spacetime) :
    sl2MulAut Λ (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (((spinorToLorentz Λ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) a) :=
  by rfl
@[simp] theorem toAdd_sl2MulAut (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : Multiplicative Spacetime) :
    Multiplicative.toAdd (sl2MulAut Λ x) =
      ((spinorToLorentz Λ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
        (Multiplicative.toAdd x) := by rfl

/-- The inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ group
$\mathbb{R}^4 \rtimes \mathrm{SL}(2, \mathbb{C})$ double-covering the restricted Poincaré group. -/
abbrev InhomogeneousSL2C :=
  Multiplicative Spacetime ⋊[sl2MulAut] Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- Pair constructor $\{\vec{a}, \Lambda\} \in \mathscr{P}$ for the Poincaré group. -/
def poincareMk (a : Spacetime) (Λ : LorentzGroup4) : PoincareGroup := ⟨Multiplicative.ofAdd a, Λ⟩
theorem poincareMk_def (a : Spacetime) (Λ : LorentzGroup4) :
    poincareMk a Λ = ⟨Multiplicative.ofAdd a, Λ⟩ := by rfl
@[simp] theorem poincareMk_left (a : Spacetime) (Λ : LorentzGroup4) :
    (poincareMk a Λ).left = Multiplicative.ofAdd a := by rfl
@[simp] theorem poincareMk_right (a : Spacetime) (Λ : LorentzGroup4) :
    (poincareMk a Λ).right = Λ := by rfl
@[simp] theorem poincareMk_one : poincareMk 0 1 = 1 := by rfl

theorem poincareMk_mul (a₁ : Spacetime) (A₁ : LorentzGroup4) (a₂ : Spacetime) (A₂ : LorentzGroup4) :
    poincareMk a₁ A₁ * poincareMk a₂ A₂ =
      poincareMk (a₁ + (A₁ : Spacetime → Spacetime) a₂) (A₁ * A₂) := by
  apply SemidirectProduct.ext <;> simp

theorem poincareMk_inv (a : Spacetime) (A : LorentzGroup4) :
    (poincareMk a A)⁻¹ = poincareMk (-((A⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a) A⁻¹ := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.inv_left, poincareMk_right, poincareMk_left, poincareMk_left, ← ofAdd_neg,
      lorentzMulAut_apply_ofAdd, map_neg]; rfl
  · rw [SemidirectProduct.inv_right, poincareMk_right, poincareMk_right]

/-- Pair constructor $\{\vec{a}, \Lambda\}$ for inhomogeneous $\mathrm{SL}(2, \mathbb{C})$. -/
def inhomSL2CMk (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : InhomogeneousSL2C :=
  ⟨Multiplicative.ofAdd a, Λ⟩
theorem inhomSL2CMk_def (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    inhomSL2CMk a Λ = ⟨Multiplicative.ofAdd a, Λ⟩ := by rfl
@[simp] theorem inhomSL2CMk_left (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (inhomSL2CMk a Λ).left = Multiplicative.ofAdd a := by rfl
@[simp] theorem inhomSL2CMk_right (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (inhomSL2CMk a Λ).right = Λ := by rfl
@[simp] theorem inhomSL2CMk_one : inhomSL2CMk 0 1 = 1 := by rfl

theorem inhomSL2CMk_mul (a₁ : Spacetime) (Λ₁ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a₂ : Spacetime) (Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    inhomSL2CMk a₁ Λ₁ * inhomSL2CMk a₂ Λ₂ =
      inhomSL2CMk (a₁ + ((spinorToLorentz Λ₁ : LorentzGroup4) : Spacetime → Spacetime) a₂)
        (Λ₁ * Λ₂) := by
  apply SemidirectProduct.ext <;> simp

theorem inhomSL2CMk_inv (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (inhomSL2CMk a Λ)⁻¹ =
      inhomSL2CMk (-((spinorToLorentz Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a) Λ⁻¹ := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.inv_left, inhomSL2CMk_right, inhomSL2CMk_left, inhomSL2CMk_left,
      ← ofAdd_neg, sl2MulAut_apply_ofAdd, map_neg]; rfl
  · rw [SemidirectProduct.inv_right, inhomSL2CMk_right, inhomSL2CMk_right]

/-- The restricted Poincaré subgroup $\mathscr{P}_+^\uparrow = \mathbb{R}^4 \rtimes L_+^\uparrow$
inside `PoincareGroup`. -/
@[expose] noncomputable def RestrictedPoincareGroup : Subgroup PoincareGroup :=
  RestrictedLorentzGroup4.comap SemidirectProduct.rightHom

@[simp] theorem mem_restrictedPoincareGroup_iff (g : PoincareGroup) :
    g ∈ RestrictedPoincareGroup ↔ g.right ∈ RestrictedLorentzGroup4 := Iff.rfl

/-- Canonical covering homomorphism from `InhomogeneousSL2C` to `PoincareGroup` induced by
`spinorToLorentz`. -/
noncomputable def inhomSL2CToPoincare : InhomogeneousSL2C →* PoincareGroup :=
  SemidirectProduct.map (MonoidHom.id (Multiplicative Spacetime))
    (RestrictedLorentzGroup4.subtype.comp spinorToLorentz) (fun _ ↦ rfl)

@[simp] theorem inhomSL2CToPoincare_mk (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    inhomSL2CToPoincare (inhomSL2CMk a Λ) = poincareMk a (spinorToLorentz Λ) := by rfl

theorem range_inhomSL2CToPoincare : inhomSL2CToPoincare.range = RestrictedPoincareGroup := by
  ext g; refine ⟨by rintro ⟨h, rfl⟩; exact (spinorToLorentz h.right).2, fun hg ↦ ?_⟩
  obtain ⟨M, hM⟩ := spinorToLorentz_surjective ⟨g.right, hg⟩
  exact ⟨⟨g.left, M⟩, SemidirectProduct.ext rfl (congrArg Subtype.val hM)⟩

/-- Surjective covering homomorphism from `InhomogeneousSL2C` onto `RestrictedPoincareGroup`. -/
noncomputable def inhomSL2CToRestrictedPoincare :
    InhomogeneousSL2C →* RestrictedPoincareGroup :=
  inhomSL2CToPoincare.codRestrict RestrictedPoincareGroup (fun h ↦ (spinorToLorentz h.right).2)

theorem inhomSL2CToRestrictedPoincare_surjective :
    Function.Surjective inhomSL2CToRestrictedPoincare := by
  rintro ⟨g, hg⟩
  obtain ⟨M, hM⟩ := spinorToLorentz_surjective ⟨g.right, hg⟩
  exact ⟨⟨g.left, M⟩, Subtype.ext (SemidirectProduct.ext rfl (congrArg Subtype.val hM))⟩

/-- Affine spacetime action $(\vec{a}, \Lambda) \cdot x = Y(\Lambda) x + \vec{a}$ of
`InhomogeneousSL2C` on `Spacetime`. -/
noncomputable def inhomSL2CSpacetimeAct (g : InhomogeneousSL2C) (x : Spacetime) : Spacetime :=
  ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime) x +
    Multiplicative.toAdd g.left

theorem inhomSL2CSpacetimeAct_def (g : InhomogeneousSL2C) (x : Spacetime) :
    inhomSL2CSpacetimeAct g x =
      ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime) x +
        Multiplicative.toAdd g.left := by rfl

/-- `MulAction` of `InhomogeneousSL2C` on `Spacetime` via `inhomSL2CSpacetimeAct`. -/
noncomputable instance instMulActionInhomogeneousSL2CSpacetime :
    MulAction InhomogeneousSL2C Spacetime where
  smul := inhomSL2CSpacetimeAct
  one_smul x := by
    change ((spinorToLorentz (1 : InhomogeneousSL2C).right : LorentzGroup4) :
      Spacetime → Spacetime) x + Multiplicative.toAdd (1 : InhomogeneousSL2C).left = x
    simp; rfl
  mul_smul g h x := by
    change ((spinorToLorentz (g.right * h.right) : LorentzGroup4) : Spacetime → Spacetime) x +
      Multiplicative.toAdd (g.left * sl2MulAut g.right h.left) =
      ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime)
        (((spinorToLorentz h.right : LorentzGroup4) : Spacetime → Spacetime) x +
          Multiplicative.toAdd h.left) +
        Multiplicative.toAdd g.left
    rw [toAdd_mul, toAdd_sl2MulAut, map_mul, Subgroup.coe_mul]
    let Lg := ((spinorToLorentz g.right : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
    let Lh := ((spinorToLorentz h.right : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
    change Lg (Lh x) + (Multiplicative.toAdd g.left + Lg (Multiplicative.toAdd h.left)) =
      Lg (Lh x + Multiplicative.toAdd h.left) + Multiplicative.toAdd g.left
    rw [map_add]; abel

@[simp] theorem inhomSL2C_smul_apply (g : InhomogeneousSL2C) (x : Spacetime) :
    g • x = ((spinorToLorentz g.right : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x +
      Multiplicative.toAdd g.left := by rfl
theorem inhomSL2CMk_smul (a : Spacetime) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : Spacetime) :
    inhomSL2CMk a Λ • x =
      ((spinorToLorentz Λ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x + a := by rfl

/-! ### Physical Lorentz Boosts, Rapidity Form, and Canonical Generators -/

/-- Relativistic Lorentz factor $\gamma(\beta) = 1 / \sqrt{1 - \beta^2}$. -/
noncomputable def lorentzGamma (β : ℝ) : ℝ := 1 / Real.sqrt (1 - β ^ 2)
theorem lorentzGamma_def (β : ℝ) : lorentzGamma β = 1 / Real.sqrt (1 - β ^ 2) := by rfl
@[simp] theorem lorentzGamma_zero : lorentzGamma 0 = 1 := by simp [lorentzGamma_def]
@[simp] theorem lorentzGamma_neg (β : ℝ) : lorentzGamma (-β) = lorentzGamma β := by
  simp [lorentzGamma_def]

theorem lorentzGamma_pos {β : ℝ} (hβ : |β| < 1) : 0 < lorentzGamma β := by
  rw [lorentzGamma_def, one_div]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by have := abs_lt.mp hβ; nlinarith))

theorem lorentzGamma_sq_mul {β : ℝ} (hβ : |β| < 1) : lorentzGamma β ^ 2 * (1 - β ^ 2) = 1 := by
  have h1 : 0 < 1 - β ^ 2 := by have := abs_lt.mp hβ; nlinarith
  rw [lorentzGamma_def, div_pow, one_pow, Real.sq_sqrt h1.le, one_div_mul_cancel h1.ne']

/-- Physical Lorentz boost in the $x^1$-direction with light speed $c$ and dimensionless velocity
$\beta = v / c$. -/
noncomputable def lorentzBoostX1Physical (c β : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2
        ![lorentzGamma β * (x 0 - (β / c) * x 1),
          lorentzGamma β * (-β * c * x 0 + x 1), x 2, x 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

theorem lorentzBoostX1Physical_apply (c β : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c β x = WithLp.toLp 2
      ![lorentzGamma β * (x 0 - (β / c) * x 1),
        lorentzGamma β * (-β * c * x 0 + x 1), x 2, x 3] := by rfl
@[simp] theorem lorentzBoostX1Physical_apply_0 (c β : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c β x 0 = lorentzGamma β * (x 0 - (β / c) * x 1) := by rfl
@[simp] theorem lorentzBoostX1Physical_apply_1 (c β : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c β x 1 = lorentzGamma β * (-β * c * x 0 + x 1) := by rfl
@[simp] theorem lorentzBoostX1Physical_apply_2 (c β : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c β x 2 = x 2 := by rfl
@[simp] theorem lorentzBoostX1Physical_apply_3 (c β : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c β x 3 = x 3 := by rfl

/-- Explicit coordinate formula for the inverse physical boost `lorentzBoostX1Physical c (-β)`. -/
theorem lorentzBoostX1Physical_neg_apply (c β : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c (-β) x = WithLp.toLp 2
      ![lorentzGamma β * (x 0 + (β / c) * x 1),
        lorentzGamma β * (β * c * x 0 + x 1), x 2, x 3] := by
  ext i; fin_cases i <;> simp [neg_div]

/-- Composing `lorentzBoostX1Physical c β` with `lorentzBoostX1Physical c (-β)` yields the
identity for $c > 0$ and $|\beta| < 1$. -/
theorem lorentzBoostX1Physical_comp_neg {c β : ℝ} (hc : 0 < c) (hβ : |β| < 1) :
    (lorentzBoostX1Physical c β).comp (lorentzBoostX1Physical c (-β)) =
      ContinuousLinearMap.id ℝ Spacetime := by
  have hc0 : c ≠ 0 := hc.ne'; have hγ := lorentzGamma_sq_mul hβ
  ext x i; fin_cases i <;> simp [neg_div]
  · field_simp [hc0]; linear_combination c * x 0 * hγ
  · field_simp [hc0]; linear_combination x 1 * hγ

/-- Composing `lorentzBoostX1Physical c (-β)` with `lorentzBoostX1Physical c β` yields the
identity for $c > 0$ and $|\beta| < 1$. -/
theorem lorentzBoostX1Physical_neg_comp {c β : ℝ} (hc : 0 < c) (hβ : |β| < 1) :
    (lorentzBoostX1Physical c (-β)).comp (lorentzBoostX1Physical c β) =
      ContinuousLinearMap.id ℝ Spacetime := by
  have h := lorentzBoostX1Physical_comp_neg hc (abs_neg β ▸ hβ); rwa [neg_neg] at h

/-- Physical $x^1$-boost preserves the speed-$c$ Minkowski quadratic interval
$-c^2 (x^0)^2 + (x^1)^2 + (x^2)^2 + (x^3)^2$. -/
theorem lorentzBoostX1Physical_preserves_interval {c β : ℝ} (hc : 0 < c) (hβ : |β| < 1)
    (x : Spacetime) :
    -c ^ 2 * (lorentzBoostX1Physical c β x 0) ^ 2 + (lorentzBoostX1Physical c β x 1) ^ 2 +
      (lorentzBoostX1Physical c β x 2) ^ 2 + (lorentzBoostX1Physical c β x 3) ^ 2 =
      -c ^ 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp only [lorentzBoostX1Physical_apply_0, lorentzBoostX1Physical_apply_1,
    lorentzBoostX1Physical_apply_2, lorentzBoostX1Physical_apply_3]
  have hc0 : c * (β / c) = β := mul_div_cancel₀ β hc.ne'
  have h0 : c * (lorentzGamma β * (x 0 - β / c * x 1)) =
      lorentzGamma β * (c * x 0 - β * x 1) := by linear_combination -lorentzGamma β * x 1 * hc0
  linear_combination -(c * (lorentzGamma β * (x 0 - β / c * x 1)) +
    lorentzGamma β * (c * x 0 - β * x 1)) * h0 +
    (-c ^ 2 * x 0 ^ 2 + x 1 ^ 2) * lorentzGamma_sq_mul hβ

theorem one_sub_tanh_sq (ζ : ℝ) : 1 - Real.tanh ζ ^ 2 = 1 / Real.cosh ζ ^ 2 := by
  have hc : Real.cosh ζ ≠ 0 := (Real.cosh_pos ζ).ne'
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]; exact Real.cosh_sq_sub_sinh_sq ζ

theorem abs_tanh_lt_one (ζ : ℝ) : |Real.tanh ζ| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  linarith [one_sub_tanh_sq ζ, show 0 < 1 / Real.cosh ζ ^ 2 by positivity]

@[simp] theorem lorentzGamma_tanh (ζ : ℝ) : lorentzGamma (Real.tanh ζ) = Real.cosh ζ := by
  rw [lorentzGamma_def, one_sub_tanh_sq, one_div, one_div, Real.sqrt_inv,
    Real.sqrt_sq (Real.cosh_pos ζ).le, inv_inv]

theorem tanh_mul_lorentzGamma_tanh (ζ : ℝ) :
    Real.tanh ζ * lorentzGamma (Real.tanh ζ) = Real.sinh ζ := by
  rw [lorentzGamma_tanh, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos ζ).ne']

/-- Hyperbolic rapidity form of `lorentzBoostX1Physical` for $\beta = \tanh \zeta$. -/
theorem lorentzBoostX1Physical_tanh (c ζ : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical c (Real.tanh ζ) x = WithLp.toLp 2
      ![Real.cosh ζ * x 0 - (Real.sinh ζ / c) * x 1,
        -c * Real.sinh ζ * x 0 + Real.cosh ζ * x 1, x 2, x 3] := by
  have hc : Real.cosh ζ ≠ 0 := (Real.cosh_pos ζ).ne'
  rw [lorentzBoostX1Physical_apply, lorentzGamma_tanh, Real.tanh_eq_sinh_div_cosh]
  ext i; fin_cases i <;> dsimp only
  · calc Real.cosh ζ * (x 0 - Real.sinh ζ / Real.cosh ζ / c * x 1)
        = Real.cosh ζ * x 0 - (Real.cosh ζ * (Real.sinh ζ / Real.cosh ζ)) / c * x 1 := by ring
      _ = Real.cosh ζ * x 0 - Real.sinh ζ / c * x 1 := by rw [mul_div_cancel₀ _ hc]
  · calc Real.cosh ζ * (-(Real.sinh ζ / Real.cosh ζ) * c * x 0 + x 1)
        = -c * (Real.cosh ζ * (Real.sinh ζ / Real.cosh ζ)) * x 0 + Real.cosh ζ * x 1 := by ring
      _ = -c * Real.sinh ζ * x 0 + Real.cosh ζ * x 1 := by rw [mul_div_cancel₀ _ hc]
  · rfl
  · rfl

private theorem mem_restricted_of_continuous_curve (γ : ℝ → LorentzGroup4) (h0 : γ 0 = 1)
    (hcont : ∀ i j : Fin 4, Continuous fun t ↦ (γ t : Spacetime ≃L[ℝ] Spacetime) (stdBasis j) i)
    (t : ℝ) : γ t ∈ RestrictedLorentzGroup4 := by
  have hc : Continuous γ := continuous_lorentzGroup4_iff.mpr (continuous_matrix fun i j ↦ by
    simpa only [Function.comp_apply, lorentzToMatrix_apply] using hcont i j)
  rw [← SetLike.mem_coe, restrictedLorentzGroup4_eq_connectedComponent_one, ← h0]
  exact (isPreconnected_univ.image γ hc.continuousOn).subset_connectedComponent
    ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩

private noncomputable def planarBoostFun (k : Fin 3) (ζ : ℝ) (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun a : Fin 4 ↦
    if a = 0 then Real.cosh ζ * x 0 + Real.sinh ζ * x k.succ
    else if a = k.succ then Real.sinh ζ * x 0 + Real.cosh ζ * x k.succ else x a

private theorem planarBoostFun_zero (k : Fin 3) (x : Spacetime) : planarBoostFun k 0 x = x := by
  ext i; simp only [planarBoostFun, PiLp.toLp_apply]; split_ifs <;> simp_all

private theorem planarBoostFun_add (k : Fin 3) (ζ₁ ζ₂ : ℝ) (x : Spacetime) :
    planarBoostFun k (ζ₁ + ζ₂) x = planarBoostFun k ζ₁ (planarBoostFun k ζ₂ x) := by
  ext i
  by_cases h0 : i = 0
  · subst h0; simp [planarBoostFun, Fin.succ_ne_zero, Real.cosh_add, Real.sinh_add]; ring
  · by_cases hk : i = k.succ
    · subst hk; simp [planarBoostFun, Fin.succ_ne_zero, Real.cosh_add, Real.sinh_add]; ring
    · simp [planarBoostFun, h0, hk]

private noncomputable def planarBoostFull (k : Fin 3) (ζ : ℝ) : LorentzGroup4 :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := planarBoostFun k ζ
      invFun := planarBoostFun k (-ζ)
      map_add' := fun x y ↦ by
        ext i; simp only [planarBoostFun, PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext i; simp only [planarBoostFun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring
      left_inv := fun x ↦ by rw [← planarBoostFun_add, neg_add_cancel, planarBoostFun_zero]
      right_inv := fun x ↦ by rw [← planarBoostFun_add, add_neg_cancel, planarBoostFun_zero] },
    fun x y ↦ by
      fin_cases k
      · change minkowskiInner (planarBoostFun 0 ζ x) (planarBoostFun 0 ζ y) = minkowskiInner x y
        simp only [minkowskiInner_def, planarBoostFun]; dsimp
        linear_combination (-x 0 * y 0 + x 1 * y 1) * Real.cosh_sq_sub_sinh_sq ζ
      · change minkowskiInner (planarBoostFun 1 ζ x) (planarBoostFun 1 ζ y) = minkowskiInner x y
        simp only [minkowskiInner_def, planarBoostFun]; dsimp
        linear_combination (-x 0 * y 0 + x 2 * y 2) * Real.cosh_sq_sub_sinh_sq ζ
      · change minkowskiInner (planarBoostFun 2 ζ x) (planarBoostFun 2 ζ y) = minkowskiInner x y
        simp only [minkowskiInner_def, planarBoostFun]; dsimp
        linear_combination (-x 0 * y 0 + x 3 * y 3) * Real.cosh_sq_sub_sinh_sq ζ⟩

@[simp] private theorem planarBoostFull_apply (k : Fin 3) (ζ : ℝ) (x : Spacetime) (i : Fin 4) :
    (planarBoostFull k ζ : Spacetime ≃L[ℝ] Spacetime) x i =
      if i = 0 then Real.cosh ζ * x 0 + Real.sinh ζ * x k.succ
      else if i = k.succ then Real.sinh ζ * x 0 + Real.cosh ζ * x k.succ else x i := rfl

private theorem planarBoostFull_add (k : Fin 3) (ζ₁ ζ₂ : ℝ) :
    planarBoostFull k (ζ₁ + ζ₂) = planarBoostFull k ζ₁ * planarBoostFull k ζ₂ := by
  ext x i; exact congrArg (fun v : Spacetime ↦ v i) (planarBoostFun_add k ζ₁ ζ₂ x)

private theorem planarBoostFull_mem_restricted (k : Fin 3) (ζ : ℝ) :
    planarBoostFull k ζ ∈ RestrictedLorentzGroup4 :=
  mem_restricted_of_continuous_curve (planarBoostFull k)
    (by ext x i; exact congrArg (fun v : Spacetime ↦ v i) (planarBoostFun_zero k x))
    (fun i j ↦ by simp only [planarBoostFull_apply]; split_ifs <;> fun_prop) ζ

/-- Unit-speed ($c = 1$) proper orthochronous Lorentz boost in the $x^1$-direction with rapidity
$\zeta$. -/
noncomputable def boostX1 (ζ : ℝ) : RestrictedLorentzGroup4 :=
  ⟨planarBoostFull 0 ζ, planarBoostFull_mem_restricted 0 ζ⟩
@[simp] theorem boostX1_apply (ζ : ℝ) (x : Spacetime) :
    ((boostX1 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x = WithLp.toLp 2
      ![Real.cosh ζ * x 0 + Real.sinh ζ * x 1,
        Real.sinh ζ * x 0 + Real.cosh ζ * x 1, x 2, x 3] :=
  by ext i; fin_cases i <;> rfl
@[simp] theorem boostX1_zero : boostX1 0 = 1 := by ext x i; fin_cases i <;> simp <;> rfl
theorem boostX1_add (ζ₁ ζ₂ : ℝ) : boostX1 (ζ₁ + ζ₂) = boostX1 ζ₁ * boostX1 ζ₂ :=
  Subtype.ext (planarBoostFull_add 0 ζ₁ ζ₂)
@[simp] theorem boostX1_neg (ζ : ℝ) : boostX1 (-ζ) = (boostX1 ζ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← boostX1_add, neg_add_cancel, boostX1_zero])

theorem lorentzBoostX1Physical_one_tanh_eq_boostX1_neg (ζ : ℝ) (x : Spacetime) :
    lorentzBoostX1Physical 1 (Real.tanh ζ) x =
      ((boostX1 (-ζ) : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x := by
  rw [lorentzBoostX1Physical_tanh, boostX1_apply]
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Unit-speed ($c = 1$) proper orthochronous Lorentz boost in the $x^2$-direction with rapidity
$\zeta$. -/
noncomputable def boostX2 (ζ : ℝ) : RestrictedLorentzGroup4 :=
  ⟨planarBoostFull 1 ζ, planarBoostFull_mem_restricted 1 ζ⟩
@[simp] theorem boostX2_apply (ζ : ℝ) (x : Spacetime) :
    ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x = WithLp.toLp 2
      ![Real.cosh ζ * x 0 + Real.sinh ζ * x 2, x 1,
        Real.sinh ζ * x 0 + Real.cosh ζ * x 2, x 3] :=
  by ext i; fin_cases i <;> rfl
@[simp] theorem boostX2_zero : boostX2 0 = 1 := by ext x i; fin_cases i <;> simp <;> rfl
theorem boostX2_add (ζ₁ ζ₂ : ℝ) : boostX2 (ζ₁ + ζ₂) = boostX2 ζ₁ * boostX2 ζ₂ :=
  Subtype.ext (planarBoostFull_add 1 ζ₁ ζ₂)
@[simp] theorem boostX2_neg (ζ : ℝ) : boostX2 (-ζ) = (boostX2 ζ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← boostX2_add, neg_add_cancel, boostX2_zero])

/-- Unit-speed ($c = 1$) proper orthochronous Lorentz boost in the $x^3$-direction with rapidity
$\zeta$. -/
noncomputable def boostX3 (ζ : ℝ) : RestrictedLorentzGroup4 :=
  ⟨planarBoostFull 2 ζ, planarBoostFull_mem_restricted 2 ζ⟩
@[simp] theorem boostX3_apply (ζ : ℝ) (x : Spacetime) :
    ((boostX3 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x = WithLp.toLp 2
      ![Real.cosh ζ * x 0 + Real.sinh ζ * x 3, x 1, x 2,
        Real.sinh ζ * x 0 + Real.cosh ζ * x 3] :=
  by ext i; fin_cases i <;> rfl
@[simp] theorem boostX3_zero : boostX3 0 = 1 := by ext x i; fin_cases i <;> simp <;> rfl
theorem boostX3_add (ζ₁ ζ₂ : ℝ) : boostX3 (ζ₁ + ζ₂) = boostX3 ζ₁ * boostX3 ζ₂ :=
  Subtype.ext (planarBoostFull_add 2 ζ₁ ζ₂)
@[simp] theorem boostX3_neg (ζ : ℝ) : boostX3 (-ζ) = (boostX3 ζ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← boostX3_add, neg_add_cancel, boostX3_zero])

/-- Spatial rotation in `RestrictedLorentzGroup4` by angle $\theta$ about the $x^3$-axis. -/
noncomputable def spatialRotX3 (θ : ℝ) : RestrictedLorentzGroup4 :=
  ofSpatialSpecialOrthogonal (rot01Iso θ) (det_rot01Iso θ)
@[simp] theorem spatialRotX3_apply (θ : ℝ) (x : Spacetime) :
    ((spatialRotX3 θ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x = WithLp.toLp 2
      ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2,
        Real.sin θ * x 1 + Real.cos θ * x 2, x 3] := by
  ext i; refine Fin.cases (by simp [spatialRotX3]) (fun j ↦ ?_) i
  rw [spatialRotX3, coe_ofSpatialSpecialOrthogonal, ofSpatialOrthogonal_apply_succ]
  fin_cases j <;> simp
@[simp] theorem spatialRotX3_zero : spatialRotX3 0 = 1 := by ext x i; fin_cases i <;> simp <;> rfl
theorem spatialRotX3_add (θ₁ θ₂ : ℝ) :
    spatialRotX3 (θ₁ + θ₂) = spatialRotX3 θ₁ * spatialRotX3 θ₂ := by
  ext x i
  change ((spatialRotX3 (θ₁ + θ₂) : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x i =
    ((spatialRotX3 θ₁ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
      (((spatialRotX3 θ₂ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x) i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
@[simp] theorem spatialRotX3_neg (θ : ℝ) : spatialRotX3 (-θ) = (spatialRotX3 θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← spatialRotX3_add, neg_add_cancel, spatialRotX3_zero])

end Papers.arxiv_2303_00156
