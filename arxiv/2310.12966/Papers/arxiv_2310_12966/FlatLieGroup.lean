module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.WeightSpaces
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Simply Connected Flat Lie Groups, Adjoint Action, and Group 1-Cocycles

This module formalizes the simply connected flat Lie group `G ≅ S ⋉ N`, its adjoint action on
`g` and `⋀^2 g`, and the uniqueness of group `1`-cocycle integration for Section 7 of Amine
Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*
(`arXiv:2310.12966v2`, lines 782–820), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.rotAngle`, `Papers.arxiv_2310_12966.rotAction`: rotation angles
  and orthogonal action of `S ≅ ℝ^{k₀}` on the weight-plane coordinates `(ℝ × ℝ)^m`.
* `Papers.arxiv_2310_12966.FlatLieGroup`: simply connected flat Lie group `G ≅ S ⋉ N` with
  exponential maps `expS`, `expN` and Lie algebra embeddings `sToAlg`, `nToAlg`.
* `Papers.arxiv_2310_12966.adS`, `Papers.arxiv_2310_12966.adN`,
  `Papers.arxiv_2310_12966.AdGroup`: adjoint representation `Ad : G →* End_ℝ(g)`.
* `Papers.arxiv_2310_12966.mapWedge2`, `Papers.arxiv_2310_12966.adWedge2Group`: exterior
  square functor and global adjoint action `Ad : G →* End_ℝ(⋀^2 g)` on bivectors.
* `Papers.arxiv_2310_12966.IsGroupOneCocycle`,
  `Papers.arxiv_2310_12966.HasInfinitesimalCocycle`: group `1`-cocycles `Π : G → ⋀^2 g` and
  their differential `d_e Π = ξ`.

## Main results

* `Papers.arxiv_2310_12966.adWedge2Group_expN_eq`: exact quadratic expansion
  `Ad_{exp(n)}(r) = r + ad_n r + (1/2) ad_n^2 r` along the nilradical `N`.
* `Papers.arxiv_2310_12966.hasDerivAt_pairWedge2_adWedge2Group_expS`,
  `Papers.arxiv_2310_12966.hasDerivAt_pairWedge2_adWedge2Group_expN`: derivatives of the
  bivector adjoint action along `1`-parameter subgroups in `S` and `N`.
* `Papers.arxiv_2310_12966.groupOneCocycle_unique`: uniqueness of group `1`-cocycle integration.
* `Papers.arxiv_2310_12966.adWedge2Group_eq_self_of_mem_invariantWedge2`: invariance of
  `(⋀^2 g)^g` under the global adjoint action `Ad_g`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 7.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Simply Connected Flat Lie Group `G ≅ S ⋉ N` -/

section FlatLieGroupDef

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- Rotation angle `θ_ℓ(s) = ∑ i, Λ ℓ i * s i` induced by `s ∈ ℝ^{k₀}` on the `ℓ`-th plane. -/
def rotAngle (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ) (ℓ : Fin m) : ℝ :=
  ∑ i : Fin k₀, Λ ℓ i * s i

@[simp] theorem rotAngle_zero (Λ : Matrix (Fin m) (Fin k₀) ℝ) (ℓ : Fin m) :
    rotAngle Λ 0 ℓ = 0 := by simp [rotAngle]

@[simp] theorem rotAngle_add (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s₁ s₂ : Fin k₀ → ℝ) (ℓ : Fin m) :
    rotAngle Λ (s₁ + s₂) ℓ = rotAngle Λ s₁ ℓ + rotAngle Λ s₂ ℓ := by
  simp [rotAngle, mul_add, Finset.sum_add_distrib]

@[simp] theorem rotAngle_neg (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ) (ℓ : Fin m) :
    rotAngle Λ (-s) ℓ = -rotAngle Λ s ℓ := by simp [rotAngle, Finset.sum_neg_distrib]

@[simp] theorem rotAngle_smul (Λ : Matrix (Fin m) (Fin k₀) ℝ) (c : ℝ) (s : Fin k₀ → ℝ)
    (ℓ : Fin m) : rotAngle Λ (c • s) ℓ = c * rotAngle Λ s ℓ := by
  simp [rotAngle, Finset.mul_sum, mul_left_comm]

/-- Rotation action `exp(ad_s)` of `s ∈ S` on `u ≅ (ℝ × ℝ)^m`. -/
noncomputable def rotAction (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ)
    (u : Fin m → ℝ × ℝ) : Fin m → ℝ × ℝ := fun ℓ ↦
  let θ := rotAngle Λ s ℓ
  (Real.cos θ * (u ℓ).1 - Real.sin θ * (u ℓ).2,
   Real.sin θ * (u ℓ).1 + Real.cos θ * (u ℓ).2)

@[simp] theorem rotAction_zero_s (Λ : Matrix (Fin m) (Fin k₀) ℝ) (u : Fin m → ℝ × ℝ) :
    rotAction Λ 0 u = u := by ext ℓ <;> simp [rotAction]

@[simp] theorem rotAction_zero_u (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ) :
    rotAction Λ s 0 = 0 := by ext ℓ <;> simp [rotAction]

theorem rotAction_add_s (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s₁ s₂ : Fin k₀ → ℝ)
    (u : Fin m → ℝ × ℝ) :
    rotAction Λ (s₁ + s₂) u = rotAction Λ s₁ (rotAction Λ s₂ u) := by
  ext ℓ <;> simp [rotAction, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rotAction_add_u (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ)
    (u₁ u₂ : Fin m → ℝ × ℝ) :
    rotAction Λ s (u₁ + u₂) = rotAction Λ s u₁ + rotAction Λ s u₂ := by
  ext ℓ <;> simp [rotAction] <;> ring

@[simp] theorem rotAction_neg_u (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ)
    (u : Fin m → ℝ × ℝ) :
    rotAction Λ s (-u) = -rotAction Λ s u := by ext ℓ <;> simp [rotAction] <;> ring

@[simp] theorem rotAction_neg_self (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ)
    (u : Fin m → ℝ × ℝ) : rotAction Λ (-s) (rotAction Λ s u) = u := by
  rw [← rotAction_add_s, neg_add_cancel, rotAction_zero_s]

@[simp] theorem rotAction_self_neg (Λ : Matrix (Fin m) (Fin k₀) ℝ) (s : Fin k₀ → ℝ)
    (u : Fin m → ℝ × ℝ) : rotAction Λ s (rotAction Λ (-s) u) = u := by
  rw [← rotAction_add_s, add_neg_cancel, rotAction_zero_s]

/-- Simply connected flat Lie group `G ≅ S ⋉ N` integrating `FlatLieAlgebra k₀ l₀ m Λ`,
parametrized in `S · N` coordinates `g = exp(s) · exp(z + u)`. -/
@[ext] structure FlatLieGroup (k₀ l₀ m : ℕ) (_Λ : Matrix (Fin m) (Fin k₀) ℝ) where
  /-- Coordinate in the abelian rotation subgroup `S ≅ ℝ^{k₀}`. -/
  sPart : Fin k₀ → ℝ
  /-- Coordinate in the central subgroup `exp(z) ≅ ℝ^{l₀}`. -/
  zPart : Fin l₀ → ℝ
  /-- Coordinate in the commutator subgroup `exp(u) ≅ (ℝ × ℝ)^m`. -/
  uPart : Fin m → ℝ × ℝ

noncomputable instance instGroupFlatLieGroup : Group (FlatLieGroup k₀ l₀ m Λ) where
  one := ⟨0, 0, 0⟩
  mul g h :=
    ⟨g.sPart + h.sPart, g.zPart + h.zPart, rotAction Λ (-h.sPart) g.uPart + h.uPart⟩
  inv g := ⟨-g.sPart, -g.zPart, -rotAction Λ g.sPart g.uPart⟩
  mul_assoc g₁ g₂ g₃ := by
    refine FlatLieGroup.ext (add_assoc _ _ _) (add_assoc _ _ _) ?_
    change rotAction Λ (-g₃.sPart) (rotAction Λ (-g₂.sPart) g₁.uPart + g₂.uPart) + g₃.uPart =
      rotAction Λ (-(g₂.sPart + g₃.sPart)) g₁.uPart + (rotAction Λ (-g₃.sPart) g₂.uPart + g₃.uPart)
    rw [rotAction_add_u, ← rotAction_add_s, neg_add, add_comm (-g₂.sPart), add_assoc]
  one_mul g := FlatLieGroup.ext (zero_add _) (zero_add _)
    (by change rotAction Λ (-g.sPart) 0 + g.uPart = g.uPart; simp)
  mul_one g := FlatLieGroup.ext (add_zero _) (add_zero _)
    (by change rotAction Λ (-0) g.uPart + 0 = g.uPart; simp)
  inv_mul_cancel g := FlatLieGroup.ext (neg_add_cancel _) (neg_add_cancel _)
    (by
      change rotAction Λ (-g.sPart) (-rotAction Λ g.sPart g.uPart) + g.uPart = 0
      rw [rotAction_neg_u, rotAction_neg_self, neg_add_cancel])

@[simp] theorem FlatLieGroup.one_sPart : (1 : FlatLieGroup k₀ l₀ m Λ).sPart = 0 := by rfl
@[simp] theorem FlatLieGroup.one_zPart : (1 : FlatLieGroup k₀ l₀ m Λ).zPart = 0 := by rfl
@[simp] theorem FlatLieGroup.one_uPart : (1 : FlatLieGroup k₀ l₀ m Λ).uPart = 0 := by rfl

@[simp] theorem FlatLieGroup.mul_sPart (g h : FlatLieGroup k₀ l₀ m Λ) :
    (g * h).sPart = g.sPart + h.sPart := by rfl

@[simp] theorem FlatLieGroup.mul_zPart (g h : FlatLieGroup k₀ l₀ m Λ) :
    (g * h).zPart = g.zPart + h.zPart := by rfl

@[simp] theorem FlatLieGroup.mul_uPart (g h : FlatLieGroup k₀ l₀ m Λ) :
    (g * h).uPart = rotAction Λ (-h.sPart) g.uPart + h.uPart := by rfl

@[simp] theorem FlatLieGroup.inv_sPart (g : FlatLieGroup k₀ l₀ m Λ) : g⁻¹.sPart = -g.sPart := by rfl
@[simp] theorem FlatLieGroup.inv_zPart (g : FlatLieGroup k₀ l₀ m Λ) : g⁻¹.zPart = -g.zPart := by rfl
@[simp] theorem FlatLieGroup.inv_uPart (g : FlatLieGroup k₀ l₀ m Λ) :
    g⁻¹.uPart = -rotAction Λ g.sPart g.uPart := by rfl

/-- Exponential embedding `exp : s → G` of the abelian subgroup `S ≅ ℝ^{k₀}`. -/
def expS (s : Fin k₀ → ℝ) : FlatLieGroup k₀ l₀ m Λ := ⟨s, 0, 0⟩

/-- Exponential embedding `exp : z ⊕ u → G` of the abelian nilradical `N ≅ ℝ^{l₀} × (ℝ × ℝ)^m`. -/
def expN (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) : FlatLieGroup k₀ l₀ m Λ := ⟨0, n.1, n.2⟩

@[simp] theorem expS_sPart (s : Fin k₀ → ℝ) :
    (expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s).sPart = s := by rfl
@[simp] theorem expS_zPart (s : Fin k₀ → ℝ) :
    (expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s).zPart = 0 := by rfl
@[simp] theorem expS_uPart (s : Fin k₀ → ℝ) :
    (expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s).uPart = 0 := by rfl

@[simp] theorem expN_sPart (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    (expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n).sPart = 0 := by rfl
@[simp] theorem expN_zPart (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    (expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n).zPart = n.1 := by rfl
@[simp] theorem expN_uPart (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    (expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n).uPart = n.2 := by rfl

@[simp] theorem expS_zero : expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) 0 = 1 := by rfl
@[simp] theorem expN_zero : expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) 0 = 1 := by rfl

theorem expS_add (s₁ s₂ : Fin k₀ → ℝ) :
    expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (s₁ + s₂) = expS s₁ * expS s₂ :=
  FlatLieGroup.ext rfl (by simp) (by simp)

theorem expN_add (n₁ n₂ : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (n₁ + n₂) = expN n₁ * expN n₂ :=
  FlatLieGroup.ext (by simp) rfl (by simp)

/-- Canonical `S · N` factorization `g = expS g.sPart * expN (g.zPart, g.uPart)`. -/
@[simp] theorem expS_mul_expN (g : FlatLieGroup k₀ l₀ m Λ) :
    expS g.sPart * expN (g.zPart, g.uPart) = g :=
  FlatLieGroup.ext (by simp) (by simp) (by simp)

/-- Conjugation action of `S` on `N`: `expS s * expN (z, u) * (expS s)⁻¹ = expN (z, rot_s u)`. -/
theorem expS_conj_expN (s : Fin k₀ → ℝ) (z : Fin l₀ → ℝ) (u : Fin m → ℝ × ℝ) :
    expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s * expN (z, u) * (expS s)⁻¹ =
      expN (z, rotAction Λ s u) :=
  FlatLieGroup.ext (by simp) (by simp) (by simp)

private lemma flat_add_apply (x y : FlatLieAlgebra k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m) :
    (x + y) idx = x idx + y idx := rfl

private lemma flat_sum_apply {ι : Type} (s : Finset ι) (f : ι → FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) : (∑ i ∈ s, f i) idx = ∑ i ∈ s, f i idx := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, flat_add_apply, ih]

/-- Linear embedding of `s`-coordinates into `FlatLieAlgebra k₀ l₀ m Λ`. -/
def sToAlg : (Fin k₀ → ℝ) →ₗ[ℝ] FlatLieAlgebra k₀ l₀ m Λ where
  toFun s idx := match idx with
    | Sum.inl i => s i
    | Sum.inr _ => 0
  map_add' _ _ := by
    ext idx; rcases idx with i | j | ⟨ℓ, p⟩
    · rfl
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring
  map_smul' c _ := by
    ext idx; rcases idx with i | j | ⟨ℓ, p⟩
    · rfl
    · change (0 : ℝ) = c * 0; ring
    · change (0 : ℝ) = c * 0; ring

/-- Linear embedding of nilradical `(z, u)`-coordinates into `FlatLieAlgebra k₀ l₀ m Λ`. -/
def nToAlg : ((Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) →ₗ[ℝ] FlatLieAlgebra k₀ l₀ m Λ where
  toFun n idx := match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl j) => n.1 j
    | Sum.inr (Sum.inr (ℓ, ⟨0, _⟩)) => (n.2 ℓ).1
    | Sum.inr (Sum.inr (ℓ, ⟨1, _⟩)) => (n.2 ℓ).2
  map_add' _ _ := by
    ext idx; rcases idx with i | j | ⟨ℓ, p⟩
    · change (0 : ℝ) = 0 + 0; ring
    · rfl
    · match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  map_smul' c _ := by
    ext idx; rcases idx with i | j | ⟨ℓ, p⟩
    · change (0 : ℝ) = c * 0; ring
    · rfl
    · match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

@[simp] theorem sToAlg_inl (s : Fin k₀ → ℝ) (i : Fin k₀) :
    sToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s (Sum.inl i) = s i := by rfl

@[simp] theorem sToAlg_inr (s : Fin k₀ → ℝ) (x : Fin l₀ ⊕ (Fin m × Fin 2)) :
    sToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s (Sum.inr x) = 0 := by rfl

@[simp] theorem nToAlg_inl (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (i : Fin k₀) :
    nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n (Sum.inl i) = 0 := by rfl

@[simp] theorem nToAlg_z (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (j : Fin l₀) :
    nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n (Sum.inr (Sum.inl j)) = n.1 j := by rfl

@[simp] theorem nToAlg_dOdd (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (ℓ : Fin m) :
    nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n (Sum.inr (Sum.inr (ℓ, 0))) = (n.2 ℓ).1 := by
  rfl

@[simp] theorem nToAlg_dEven (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (ℓ : Fin m) :
    nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n (Sum.inr (Sum.inr (ℓ, 1))) = (n.2 ℓ).2 := by
  rfl

theorem sToAlg_mem_sSubspace (s : Fin k₀ → ℝ) :
    sToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s ∈ sSubspace k₀ l₀ m Λ := by
  have h : sToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s =
      ∑ i : Fin k₀, s i • sVec k₀ l₀ m Λ i := by
    ext idx; rw [flat_sum_apply]
    rcases idx with i | j | ⟨ℓ, p⟩
    · simp
    · simp
    · match p with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
  rw [h]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (sVec_mem_sSubspace i)

theorem nToAlg_mem_zSubspace_sup_uSubspace (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n ∈
      zSubspace k₀ l₀ m Λ ⊔ uSubspace k₀ l₀ m Λ := by
  have h : nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n =
      (∑ j : Fin l₀, n.1 j • zVec k₀ l₀ m Λ j) +
      (∑ ℓ : Fin m, ((n.2 ℓ).1 • dOdd k₀ l₀ m Λ ℓ + (n.2 ℓ).2 • dEven k₀ l₀ m Λ ℓ)) := by
    ext idx
    rw [flat_add_apply, flat_sum_apply, flat_sum_apply]
    simp only [flat_add_apply, FlatLieAlgebra.smul_apply]
    rcases idx with i | j | ⟨ℓ, p⟩
    · simp
    · simp
    · match p with
      | ⟨0, _⟩ =>
          change (n.2 ℓ).1 = (∑ j : Fin l₀, n.1 j * zVec k₀ l₀ m Λ j (Sum.inr (Sum.inr (ℓ, 0)))) +
            ∑ ℓ' : Fin m, ((n.2 ℓ').1 * dOdd k₀ l₀ m Λ ℓ' (Sum.inr (Sum.inr (ℓ, 0))) +
              (n.2 ℓ').2 * dEven k₀ l₀ m Λ ℓ' (Sum.inr (Sum.inr (ℓ, 0))))
          simp
      | ⟨1, _⟩ =>
          change (n.2 ℓ).2 = (∑ j : Fin l₀, n.1 j * zVec k₀ l₀ m Λ j (Sum.inr (Sum.inr (ℓ, 1)))) +
            ∑ ℓ' : Fin m, ((n.2 ℓ').1 * dOdd k₀ l₀ m Λ ℓ' (Sum.inr (Sum.inr (ℓ, 1))) +
              (n.2 ℓ').2 * dEven k₀ l₀ m Λ ℓ' (Sum.inr (Sum.inr (ℓ, 1))))
          simp
  rw [h]
  exact Submodule.add_mem_sup
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (zVec_mem_zSubspace j))
    (Submodule.sum_mem _ fun ℓ _ ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (dOdd_mem_uSubspace ℓ))
      (Submodule.smul_mem _ _ (dEven_mem_uSubspace ℓ)))

@[simp] theorem bracket_nToAlg_nToAlg (n₁ n₂ : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    ⁅nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n₁,
     nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n₂⁆ = 0 := by
  ext idx; rw [flatLieAlgebra_bracket]
  rcases idx with i | j | ⟨ℓ, p⟩
  · exact flatLieBracket_inl ..
  · exact flatLieBracket_inr_inl ..
  · match p with
    | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (ℓ, 0))) = 0; simp
    | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (ℓ, 1))) = 0; simp

@[simp] theorem bracket_nToAlg_bracket (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ))
    (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    ⁅nToAlg (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n, ⁅x, y⁆⁆ = 0 := by
  ext idx; rw [flatLieAlgebra_bracket]
  rcases idx with i | j | ⟨ℓ, p⟩
  · exact flatLieBracket_inl ..
  · exact flatLieBracket_inr_inl ..
  · match p with
    | ⟨0, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (ℓ, 0))) = 0
        simp [flatLieAlgebra_bracket]
    | ⟨1, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (ℓ, 1))) = 0
        simp [flatLieAlgebra_bracket]

end FlatLieGroupDef

/-! ### 2. Adjoint Action on `g` and `⋀^2 g` -/

section AdjointAction

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- Adjoint action `Ad_{expS s}` of `s ∈ S` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
noncomputable def adS (s : Fin k₀ → ℝ) : Module.End ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x idx := match idx with
    | Sum.inl i => x (Sum.inl i)
    | Sum.inr (Sum.inl j) => x (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inr (ℓ, ⟨0, _⟩)) =>
        Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) -
        Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1)))
    | Sum.inr (Sum.inr (ℓ, ⟨1, _⟩)) =>
        Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) +
        Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1)))
  map_add' x y := by
    ext idx; rcases idx with i | j | ⟨ℓ, p⟩
    · rfl
    · rfl
    · match p with
      | ⟨0, _⟩ =>
          change Real.cos (rotAngle Λ s ℓ) * (x (Sum.inr (Sum.inr (ℓ, 0))) +
              y (Sum.inr (Sum.inr (ℓ, 0)))) - Real.sin (rotAngle Λ s ℓ) *
              (x (Sum.inr (Sum.inr (ℓ, 1))) + y (Sum.inr (Sum.inr (ℓ, 1)))) =
            (Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) -
              Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1)))) +
            (Real.cos (rotAngle Λ s ℓ) * y (Sum.inr (Sum.inr (ℓ, 0))) -
              Real.sin (rotAngle Λ s ℓ) * y (Sum.inr (Sum.inr (ℓ, 1))))
          ring
      | ⟨1, _⟩ =>
          change Real.sin (rotAngle Λ s ℓ) * (x (Sum.inr (Sum.inr (ℓ, 0))) +
              y (Sum.inr (Sum.inr (ℓ, 0)))) + Real.cos (rotAngle Λ s ℓ) *
              (x (Sum.inr (Sum.inr (ℓ, 1))) + y (Sum.inr (Sum.inr (ℓ, 1)))) =
            (Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) +
              Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1)))) +
            (Real.sin (rotAngle Λ s ℓ) * y (Sum.inr (Sum.inr (ℓ, 0))) +
              Real.cos (rotAngle Λ s ℓ) * y (Sum.inr (Sum.inr (ℓ, 1))))
          ring
  map_smul' c x := by
    ext idx; rcases idx with i | j | ⟨ℓ, p⟩
    · rfl
    · rfl
    · match p with
      | ⟨0, _⟩ =>
          change Real.cos (rotAngle Λ s ℓ) * (c * x (Sum.inr (Sum.inr (ℓ, 0)))) -
              Real.sin (rotAngle Λ s ℓ) * (c * x (Sum.inr (Sum.inr (ℓ, 1)))) =
            c * (Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) -
              Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1))))
          ring
      | ⟨1, _⟩ =>
          change Real.sin (rotAngle Λ s ℓ) * (c * x (Sum.inr (Sum.inr (ℓ, 0)))) +
              Real.cos (rotAngle Λ s ℓ) * (c * x (Sum.inr (Sum.inr (ℓ, 1)))) =
            c * (Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) +
              Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1))))
          ring

/-- Adjoint action `Ad_{expN n} = id + ad_{nToAlg n}` of `n ∈ N` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
noncomputable def adN (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    Module.End ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  LinearMap.id + LieModule.toEnd ℝ (FlatLieAlgebra k₀ l₀ m Λ) (FlatLieAlgebra k₀ l₀ m Λ)
    (nToAlg n)

@[simp] theorem adS_inl (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ) (i : Fin k₀) :
    adS (Λ := Λ) s x (Sum.inl i) = x (Sum.inl i) := by rfl

@[simp] theorem adS_z (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin l₀) :
    adS (Λ := Λ) s x (Sum.inr (Sum.inl j)) = x (Sum.inr (Sum.inl j)) := by rfl

@[simp] theorem adS_dOdd (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ) (ℓ : Fin m) :
    adS (Λ := Λ) s x (Sum.inr (Sum.inr (ℓ, 0))) =
      Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) -
      Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1))) := by rfl

@[simp] theorem adS_dEven (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ) (ℓ : Fin m) :
    adS (Λ := Λ) s x (Sum.inr (Sum.inr (ℓ, 1))) =
      Real.sin (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) +
      Real.cos (rotAngle Λ s ℓ) * x (Sum.inr (Sum.inr (ℓ, 1))) := by rfl

@[simp] theorem adN_apply (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    adN (Λ := Λ) n x = x + ⁅nToAlg (Λ := Λ) n, x⁆ := by rfl

@[simp] theorem adS_zero :
    adS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) 0 = LinearMap.id := by
  ext x idx; rcases idx with i | j | ⟨ℓ, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change adS (Λ := Λ) 0 x (Sum.inr (Sum.inr (ℓ, 0))) = _; simp
    | ⟨1, _⟩ => change adS (Λ := Λ) 0 x (Sum.inr (Sum.inr (ℓ, 1))) = _; simp

theorem adS_add (s₁ s₂ : Fin k₀ → ℝ) :
    adS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (s₁ + s₂) = adS s₁ ∘ₗ adS s₂ := by
  ext x idx; rcases idx with i | j | ⟨ℓ, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ =>
        change adS (Λ := Λ) (s₁ + s₂) x (Sum.inr (Sum.inr (ℓ, 0))) =
          adS (Λ := Λ) s₁ (adS (Λ := Λ) s₂ x) (Sum.inr (Sum.inr (ℓ, 0)))
        simp [Real.cos_add, Real.sin_add]; ring
    | ⟨1, _⟩ =>
        change adS (Λ := Λ) (s₁ + s₂) x (Sum.inr (Sum.inr (ℓ, 1))) =
          adS (Λ := Λ) s₁ (adS (Λ := Λ) s₂ x) (Sum.inr (Sum.inr (ℓ, 1)))
        simp [Real.cos_add, Real.sin_add]; ring

@[simp] theorem adS_sToAlg (s s' : Fin k₀ → ℝ) :
    adS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s (sToAlg s') = sToAlg s' := by
  ext idx; rcases idx with i | j | ⟨ℓ, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change adS (Λ := Λ) s (sToAlg s') (Sum.inr (Sum.inr (ℓ, 0))) = _; simp
    | ⟨1, _⟩ => change adS (Λ := Λ) s (sToAlg s') (Sum.inr (Sum.inr (ℓ, 1))) = _; simp

@[simp] theorem adS_nToAlg (s : Fin k₀ → ℝ) (z : Fin l₀ → ℝ) (u : Fin m → ℝ × ℝ) :
    adS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s (nToAlg (z, u)) =
      nToAlg (z, rotAction Λ s u) := by
  ext idx; rcases idx with i | j | ⟨ℓ, p⟩
  · rfl
  · rfl
  · match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

theorem adS_bracket (s : Fin k₀ → ℝ) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    adS s ⁅x, y⁆ = ⁅adS s x, adS s y⁆ := by
  ext idx; rcases idx with i | j | ⟨ℓ, p⟩
  · change ⁅x, y⁆ (Sum.inl i) = ⁅adS s x, adS s y⁆ (Sum.inl i); simp [flatLieAlgebra_bracket]
  · change ⁅x, y⁆ (Sum.inr (Sum.inl j)) = ⁅adS s x, adS s y⁆ (Sum.inr (Sum.inl j))
    simp [flatLieAlgebra_bracket]
  · match p with
    | ⟨0, _⟩ =>
        change adS s ⁅x, y⁆ (Sum.inr (Sum.inr (ℓ, 0))) =
          ⁅adS s x, adS s y⁆ (Sum.inr (Sum.inr (ℓ, 0)))
        simp only [adS_dOdd, adS_dEven, flatLieAlgebra_bracket, flatLieBracket_dOdd,
          flatLieBracket_dEven, adS_inl, mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    | ⟨1, _⟩ =>
        change adS s ⁅x, y⁆ (Sum.inr (Sum.inr (ℓ, 1))) =
          ⁅adS s x, adS s y⁆ (Sum.inr (Sum.inr (ℓ, 1)))
        simp only [adS_dOdd, adS_dEven, flatLieAlgebra_bracket, flatLieBracket_dOdd,
          flatLieBracket_dEven, adS_inl, mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem adN_zero :
    adN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) 0 = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp

theorem adN_add (n₁ n₂ : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    adN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (n₁ + n₂) = adN n₁ ∘ₗ adN n₂ :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, adN_apply, map_add, add_lie, bracket_nToAlg_bracket]
    abel

private lemma bracket_bracket_eq_zero (a b c d : FlatLieAlgebra k₀ l₀ m Λ) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0 := by
  ext idx; rw [flatLieAlgebra_bracket]
  rcases idx with i | j | ⟨ℓ, p⟩
  · exact flatLieBracket_inl ..
  · exact flatLieBracket_inr_inl ..
  · match p with
    | ⟨0, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (ℓ, 0))) = 0
        simp [flatLieAlgebra_bracket]
    | ⟨1, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (ℓ, 1))) = 0
        simp [flatLieAlgebra_bracket]

theorem adN_bracket (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    adN n ⁅x, y⁆ = ⁅adN n x, adN n y⁆ := by
  have h1 : ⁅x, ⁅nToAlg (Λ := Λ) n, y⁆⁆ + ⁅⁅nToAlg (Λ := Λ) n, x⁆, y⁆ = 0 := by
    have hl := leibniz_lie (nToAlg (Λ := Λ) n) x y
    rw [bracket_nToAlg_bracket] at hl
    rw [add_comm]; exact hl.symm
  simp only [adN_apply, bracket_nToAlg_bracket, add_zero, add_lie, lie_add,
    bracket_bracket_eq_zero]
  calc ⁅x, y⁆ = ⁅x, y⁆ + (⁅x, ⁅nToAlg (Λ := Λ) n, y⁆⁆ + ⁅⁅nToAlg (Λ := Λ) n, x⁆, y⁆) := by
        rw [h1, add_zero]
    _ = ⁅x, y⁆ + ⁅⁅nToAlg (Λ := Λ) n, x⁆, y⁆ + ⁅x, ⁅nToAlg (Λ := Λ) n, y⁆⁆ := by abel

private lemma adN_comp_adS (z : Fin l₀ → ℝ) (u : Fin m → ℝ × ℝ) (s : Fin k₀ → ℝ) :
    adN (Λ := Λ) (z, u) ∘ₗ adS s = adS s ∘ₗ adN (z, rotAction Λ (-s) u) :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, adN_apply, map_add, adS_bracket, adS_nToAlg,
      rotAction_self_neg]

/-- Adjoint representation `Ad : G →* End_ℝ(g)` given by `Ad_{s · n} = Ad_s ∘ Ad_n`. -/
noncomputable def AdGroup :
    FlatLieGroup k₀ l₀ m Λ →* Module.End ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun g := adS g.sPart ∘ₗ adN (g.zPart, g.uPart)
  map_one' := by
    change adS (0 : Fin k₀ → ℝ) ∘ₗ adN (0 : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) = LinearMap.id; simp
  map_mul' g h := by
    change adS (g.sPart + h.sPart) ∘ₗ adN (g.zPart + h.zPart,
        rotAction Λ (-h.sPart) g.uPart + h.uPart) =
      (adS g.sPart ∘ₗ adN (g.zPart, g.uPart)) ∘ₗ (adS h.sPart ∘ₗ adN (h.zPart, h.uPart))
    have hn : (g.zPart + h.zPart, rotAction Λ (-h.sPart) g.uPart + h.uPart) =
        (g.zPart, rotAction Λ (-h.sPart) g.uPart) + (h.zPart, h.uPart) := rfl
    rw [hn, adS_add, adN_add]
    calc (adS g.sPart ∘ₗ adS h.sPart) ∘ₗ (adN (g.zPart, rotAction Λ (-h.sPart) g.uPart) ∘ₗ
            adN (h.zPart, h.uPart))
        = adS g.sPart ∘ₗ (adS h.sPart ∘ₗ adN (g.zPart, rotAction Λ (-h.sPart) g.uPart)) ∘ₗ
            adN (h.zPart, h.uPart) := by simp [LinearMap.comp_assoc]
      _ = adS g.sPart ∘ₗ (adN (g.zPart, g.uPart) ∘ₗ adS h.sPart) ∘ₗ
            adN (h.zPart, h.uPart) := by rw [← adN_comp_adS]
      _ = _ := by simp [LinearMap.comp_assoc]

@[simp] theorem AdGroup_expS (s : Fin k₀ → ℝ) :
    AdGroup (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (expS s) = adS s := by
  change adS s ∘ₗ adN 0 = adS s; simp

@[simp] theorem AdGroup_expN (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) :
    AdGroup (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (expN n) = adN n := by
  change adS 0 ∘ₗ adN n = adN n; simp

theorem AdGroup_bracket (g : FlatLieGroup k₀ l₀ m Λ) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    AdGroup g ⁅x, y⁆ = ⁅AdGroup g x, AdGroup g y⁆ := by
  change adS g.sPart (adN (g.zPart, g.uPart) ⁅x, y⁆) =
    ⁅adS g.sPart (adN (g.zPart, g.uPart) x), adS g.sPart (adN (g.zPart, g.uPart) y)⁆
  rw [adN_bracket, adS_bracket]

/-- Exterior square functor `⋀^2 f : ⋀^2 M →ₗ ⋀^2 M` sending `x ∧ y ↦ f x ∧ f y`. -/
noncomputable def mapWedge2 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ wedge2 (R := R) (f (v 0)) (f (v 1))
      map_update_add' := fun v i a b ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | simp
      map_update_smul' := fun v i c a ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | simp
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;> dsimp at hv ⊢ <;>
          first | omega | rw [hv, wedge2_self] }

@[simp] theorem mapWedge2_wedge2 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (x y : M) :
    mapWedge2 f (wedge2 (R := R) x y) = wedge2 (R := R) (f x) (f y) := by
  simp [mapWedge2, wedge2_def]

@[simp] theorem mapWedge2_id {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    mapWedge2 (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply linearMap_wedge2_ext; intro x y; simp

theorem mapWedge2_comp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M) : mapWedge2 (f ∘ₗ g) = mapWedge2 f ∘ₗ mapWedge2 g := by
  apply linearMap_wedge2_ext; intro x y; simp

theorem pairWedge2_mapWedge2 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β : Module.Dual R M) (f : M →ₗ[R] M) (r : ⋀[R]^2 M) :
    pairWedge2 α β (mapWedge2 f r) = pairWedge2 (α ∘ₗ f) (β ∘ₗ f) r := by
  have h : pairWedge2 α β ∘ₗ mapWedge2 f = pairWedge2 (α ∘ₗ f) (β ∘ₗ f) := by
    apply linearMap_wedge2_ext; intro x y; simp
  exact congrArg (fun φ : ⋀[R]^2 M →ₗ[R] R ↦ φ r) h

/-- Adjoint representation `Ad : G →* End_ℝ(⋀^2 g)` lifted to bivectors. -/
noncomputable def adWedge2Group :
    FlatLieGroup k₀ l₀ m Λ →* Module.End ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) where
  toFun g := mapWedge2 (AdGroup g)
  map_one' := by
    change mapWedge2 (AdGroup (1 : FlatLieGroup k₀ l₀ m Λ)) = LinearMap.id
    rw [map_one]; exact mapWedge2_id
  map_mul' g h := by
    change mapWedge2 (AdGroup (g * h)) = mapWedge2 (AdGroup g) ∘ₗ mapWedge2 (AdGroup h)
    rw [map_mul]; exact mapWedge2_comp _ _

@[simp] theorem adWedge2Group_wedge2 (g : FlatLieGroup k₀ l₀ m Λ)
    (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    adWedge2Group g (wedge2 (R := ℝ) x y) = wedge2 (R := ℝ) (AdGroup g x) (AdGroup g y) :=
  mapWedge2_wedge2 (AdGroup g) x y

theorem adWedge2Group_mul_apply (g h : FlatLieGroup k₀ l₀ m Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    adWedge2Group (g * h) r = adWedge2Group g (adWedge2Group h r) := by rw [map_mul]; rfl

theorem pairWedge2_adWedge2Group (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (g : FlatLieGroup k₀ l₀ m Λ) (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    pairWedge2 α β (adWedge2Group g r) = pairWedge2 (α ∘ₗ AdGroup g) (β ∘ₗ AdGroup g) r :=
  pairWedge2_mapWedge2 α β (AdGroup g) r

theorem adWedge2Group_comm_adWedge2 (g : FlatLieGroup k₀ l₀ m Λ)
    (x : FlatLieAlgebra k₀ l₀ m Λ) (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    adWedge2Group g (adWedge2 (R := ℝ) x r) =
      adWedge2 (R := ℝ) (AdGroup g x) (adWedge2Group g r) := by
  have h : adWedge2Group g ∘ₗ adWedge2 (R := ℝ) x =
      adWedge2 (R := ℝ) (AdGroup g x) ∘ₗ adWedge2Group g := by
    apply linearMap_wedge2_ext; intro u v; simp [AdGroup_bracket]
  exact congrArg (fun φ : ⋀[ℝ]^2 _ →ₗ[ℝ] ⋀[ℝ]^2 _ ↦ φ r) h

/-- Exact quadratic expansion `Ad_{exp(n)}(r) = r + ad_n r + (1/2) ad_n^2 r`. -/
theorem adWedge2Group_expN_eq (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ))
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    adWedge2Group (expN n) r =
      r + adWedge2 (R := ℝ) (nToAlg n) r +
        (1 / 2 : ℝ) • adWedge2 (R := ℝ) (nToAlg n) (adWedge2 (R := ℝ) (nToAlg n) r) := by
  have h : adWedge2Group (expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n) =
      LinearMap.id + adWedge2 (R := ℝ) (nToAlg n) +
        (1 / 2 : ℝ) • (adWedge2 (R := ℝ) (nToAlg n) ∘ₗ adWedge2 (R := ℝ) (nToAlg n)) := by
    apply linearMap_wedge2_ext; intro x y
    simp only [adWedge2Group_wedge2, AdGroup_expN, adN_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, adWedge2_wedge2,
      wedge2_add_left, wedge2_add_right, map_add, bracket_nToAlg_bracket, wedge2_zero_left,
      wedge2_zero_right, zero_add, add_zero]
    module
  exact congrArg (fun φ : ⋀[ℝ]^2 _ →ₗ[ℝ] ⋀[ℝ]^2 _ ↦ φ r) h

end AdjointAction

/-! ### 3. Group 1-Cocycles, Infinitesimal Derivative, and Uniqueness -/

section GroupCocycles

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- Bivector extensionality via all dual pairings `pairWedge2 α β`. -/
theorem wedge2_ext_pairWedge2 {r₁ r₂ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h : ∀ α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
      pairWedge2 α β r₁ = pairWedge2 α β r₂) : r₁ = r₂ := by
  rw [wedge2_eq_iff_coeffsOfWedge2_eq, coeffsOfWedge2_def, coeffsOfWedge2_def]
  ext i j <;> simp only [h]

/-- A map `P : G → ⋀^2 g` is a group `1`-cocycle (`eq:group-cocycle`) if
`P(g * h) = P(g) + Ad_g P(h)` for all `g, h ∈ G`. -/
def IsGroupOneCocycle (P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Prop :=
  ∀ g h : FlatLieGroup k₀ l₀ m Λ, P (g * h) = P g + adWedge2Group g (P h)

theorem isGroupOneCocycle_iff
    {P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)} :
    IsGroupOneCocycle P ↔
      ∀ g h : FlatLieGroup k₀ l₀ m Λ, P (g * h) = P g + adWedge2Group g (P h) :=
  Iff.rfl

/-- Infinitesimal differential condition `d_e P = ξ` (`eq:group-cocycle`). -/
def HasInfinitesimalCocycle
    (P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Prop :=
  (∀ (s : Fin k₀ → ℝ) (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)),
    HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (P (expS (t • s))))
      (pairWedge2 α β (ξ (sToAlg s))) 0) ∧
  (∀ (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)),
    HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (P (expN (t • n))))
      (pairWedge2 α β (ξ (nToAlg n))) 0)

theorem hasInfinitesimalCocycle_iff
    {P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    {ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)} :
    HasInfinitesimalCocycle P ξ ↔
      (∀ (s : Fin k₀ → ℝ) (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)),
        HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (P (expS (t • s))))
          (pairWedge2 α β (ξ (sToAlg s))) 0) ∧
      (∀ (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)),
        HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (P (expN (t • n))))
          (pairWedge2 α β (ξ (nToAlg n))) 0) :=
  Iff.rfl

theorem isGroupOneCocycle_one {P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hP : IsGroupOneCocycle P) : P 1 = 0 := by
  have h := hP 1 1
  rw [one_mul, map_one, one_apply_eq_self] at h
  have h0 : P 1 + P 1 = P 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h0

theorem isGroupOneCocycle_add
    {P₁ P₂ : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h₁ : IsGroupOneCocycle P₁) (h₂ : IsGroupOneCocycle P₂) :
    IsGroupOneCocycle (fun g ↦ P₁ g + P₂ g) := fun g h ↦ by
  dsimp only
  rw [h₁ g h, h₂ g h, map_add]; abel

theorem hasInfinitesimalCocycle_add
    {P₁ P₂ : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    {ξ₁ ξ₂ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h₁ : HasInfinitesimalCocycle P₁ ξ₁) (h₂ : HasInfinitesimalCocycle P₂ ξ₂) :
    HasInfinitesimalCocycle (fun g ↦ P₁ g + P₂ g) (ξ₁ + ξ₂) := by
  refine ⟨fun s α β ↦ ?_, fun n α β ↦ ?_⟩
  · convert (h₁.1 s α β).fun_add (h₂.1 s α β) using 1
    · ext t; simp [map_add]
    · simp [map_add]
  · convert (h₁.2 n α β).fun_add (h₂.2 n α β) using 1
    · ext t; simp [map_add]
    · simp [map_add]

/-- Coordinate derivative of `t ↦ Ad_{exp(t s)}(x)` along a `1`-parameter subgroup in `S`. -/
theorem hasDerivAt_adS_coord (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ adS (Λ := Λ) (t • s) x idx)
      (⁅sToAlg (l₀ := l₀) (Λ := Λ) s, adS (Λ := Λ) (t₀ • s) x⁆ idx) t₀ := by
  rcases idx with i | j | ⟨ℓ, p⟩
  · simp only [adS_inl, flatLieAlgebra_bracket, flatLieBracket_inl]; exact hasDerivAt_const t₀ _
  · simp only [adS_z, flatLieAlgebra_bracket, flatLieBracket_inr_inl]; exact hasDerivAt_const t₀ _
  · set θ := rotAngle Λ s ℓ
    have hθ : ∀ t : ℝ, rotAngle Λ (t • s) ℓ = t * θ := fun t ↦ rotAngle_smul Λ t s ℓ
    have hlin : HasDerivAt (fun t : ℝ ↦ t * θ) θ t₀ := by
      simpa using (hasDerivAt_id t₀).mul_const θ
    have hcos := (Real.hasDerivAt_cos (t₀ * θ)).comp t₀ hlin
    have hsin := (Real.hasDerivAt_sin (t₀ * θ)).comp t₀ hlin
    match p with
    | ⟨0, _⟩ =>
        have hbr : ⁅sToAlg (l₀ := l₀) (Λ := Λ) s, adS (Λ := Λ) (t₀ • s) x⁆
            (Sum.inr (Sum.inr (ℓ, 0))) =
            -θ * adS (Λ := Λ) (t₀ • s) x (Sum.inr (Sum.inr (ℓ, 1))) := by
          simp [flatLieAlgebra_bracket, θ, rotAngle, Finset.sum_mul, mul_assoc]
        have hd := (hcos.mul_const (x (Sum.inr (Sum.inr (ℓ, 0))))).fun_sub
          (hsin.mul_const (x (Sum.inr (Sum.inr (ℓ, 1)))))
        convert hd using 1
        · ext t
          change Real.cos (rotAngle Λ (t • s) ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) -
              Real.sin (rotAngle Λ (t • s) ℓ) * x (Sum.inr (Sum.inr (ℓ, 1))) = _
          rw [hθ]; rfl
        · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, hbr, adS_dEven, hθ]; ring
    | ⟨1, _⟩ =>
        have hbr : ⁅sToAlg (l₀ := l₀) (Λ := Λ) s, adS (Λ := Λ) (t₀ • s) x⁆
            (Sum.inr (Sum.inr (ℓ, 1))) =
            θ * adS (Λ := Λ) (t₀ • s) x (Sum.inr (Sum.inr (ℓ, 0))) := by
          simp [flatLieAlgebra_bracket, θ, rotAngle, Finset.sum_mul, mul_assoc]
        have hd := (hsin.mul_const (x (Sum.inr (Sum.inr (ℓ, 0))))).fun_add
          (hcos.mul_const (x (Sum.inr (Sum.inr (ℓ, 1)))))
        convert hd using 1
        · ext t
          change Real.sin (rotAngle Λ (t • s) ℓ) * x (Sum.inr (Sum.inr (ℓ, 0))) +
              Real.cos (rotAngle Λ (t • s) ℓ) * x (Sum.inr (Sum.inr (ℓ, 1))) = _
          rw [hθ]; rfl
        · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, hbr, adS_dOdd, hθ]; ring

private lemma flat_eq_sum_basis (x : FlatLieAlgebra k₀ l₀ m Λ) :
    x = ∑ idx : FlatLieIndex k₀ l₀ m, x idx • flatLieBasis k₀ l₀ m Λ idx := by
  ext idx
  rw [flat_sum_apply, Finset.sum_eq_single idx]
  · simp [flatLieBasis_apply]
  · intro b _ hb; simp [flatLieBasis_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Coordinate expansion of a dual functional `α` evaluated on `x ∈ FlatLieAlgebra k₀ l₀ m Λ`. -/
theorem dual_eval_eq_sum (α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (x : FlatLieAlgebra k₀ l₀ m Λ) :
    α x = ∑ idx : FlatLieIndex k₀ l₀ m, x idx * α (flatLieBasis k₀ l₀ m Λ idx) := by
  conv_lhs => rw [flat_eq_sum_basis x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul, smul_eq_mul]

private lemma hasDerivAt_dual_adS (α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (s : Fin k₀ → ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ α (adS (Λ := Λ) (t • s) x))
      (α ⁅sToAlg (l₀ := l₀) (Λ := Λ) s, adS (Λ := Λ) (t₀ • s) x⁆) t₀ := by
  have hd := HasDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦
    (hasDerivAt_adS_coord s x idx t₀).mul_const (α (flatLieBasis k₀ l₀ m Λ idx))
  convert hd using 1
  · ext t; exact dual_eval_eq_sum α _
  · exact dual_eval_eq_sum α _

private lemma hasDerivAt_dual_adN (α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ)) (x : FlatLieAlgebra k₀ l₀ m Λ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ α (adN (Λ := Λ) (t • n) x))
      (α ⁅nToAlg (Λ := Λ) n, adN (Λ := Λ) (t₀ • n) x⁆) t₀ := by
  have h1 : (fun t : ℝ ↦ α (adN (Λ := Λ) (t • n) x)) =
      fun t : ℝ ↦ α x + t * α ⁅nToAlg (Λ := Λ) n, x⁆ := by
    ext t; simp [adN_apply, map_smul, smul_lie]
  have h2 : α ⁅nToAlg (Λ := Λ) n, adN (Λ := Λ) (t₀ • n) x⁆ = α ⁅nToAlg (Λ := Λ) n, x⁆ := by
    simp [adN_apply, lie_add, bracket_nToAlg_bracket]
  rw [h1, h2]
  simpa using (hasDerivAt_const t₀ (α x)).fun_add ((hasDerivAt_id t₀).mul_const _)

private lemma wedge2_induction {Q : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) → Prop}
    (h0 : Q 0) (hw : ∀ x y, Q (wedge2 (R := ℝ) x y))
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) (hsmul : ∀ (c : ℝ) a, Q a → Q (c • a))
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Q r := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
      (∀ i ∈ s, Q (f i)) → Q (∑ i ∈ s, f i) := fun s f hf ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd _ _ (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  rw [← toWedge2_coeffsOfWedge2 r, BivectorCoeffs.toWedge2_def]
  repeat' apply hadd
  all_goals
    refine hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦ ?_
    try split_ifs
    all_goals first | exact hsmul _ _ (hw _ _) | exact h0

/-- Derivative of `t ↦ ⟨α ∧ β, Ad_{exp(t s)} r⟩` along any `1`-parameter subgroup in `S`. -/
theorem hasDerivAt_pairWedge2_adWedge2Group_expS
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) (s : Fin k₀ → ℝ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (adWedge2Group (expS (t • s)) r))
      (pairWedge2 α β (adWedge2 (R := ℝ) (sToAlg s) (adWedge2Group (expS (t₀ • s)) r))) t₀ := by
  refine wedge2_induction
    (Q := fun r ↦ HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (adWedge2Group (expS (t • s)) r))
      (pairWedge2 α β (adWedge2 (R := ℝ) (sToAlg s) (adWedge2Group (expS (t₀ • s)) r))) t₀)
    (by simpa using hasDerivAt_const t₀ (0 : ℝ)) (fun x y ↦ ?_)
    (fun _ _ ha hb ↦ by
      convert ha.fun_add hb using 1
      · ext t; simp [map_add]
      · simp [map_add])
    (fun c _ ha ↦ by
      convert ha.const_mul c using 1
      · ext t; simp [map_smul]
      · simp [map_smul]) r
  have hd := ((hasDerivAt_dual_adS α s x t₀).fun_mul (hasDerivAt_dual_adS β s y t₀)).fun_sub
    ((hasDerivAt_dual_adS α s y t₀).fun_mul (hasDerivAt_dual_adS β s x t₀))
  convert hd using 1
  · ext t; simp
  · simp; ring

/-- Derivative of `t ↦ ⟨α ∧ β, Ad_{exp(t n)} r⟩` along any `1`-parameter subgroup in `N`. -/
theorem hasDerivAt_pairWedge2_adWedge2Group_expN
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ))
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (adWedge2Group (expN (t • n)) r))
      (pairWedge2 α β (adWedge2 (R := ℝ) (nToAlg n) (adWedge2Group (expN (t₀ • n)) r))) t₀ := by
  refine wedge2_induction
    (Q := fun r ↦ HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (adWedge2Group (expN (t • n)) r))
      (pairWedge2 α β (adWedge2 (R := ℝ) (nToAlg n) (adWedge2Group (expN (t₀ • n)) r))) t₀)
    (by simpa using hasDerivAt_const t₀ (0 : ℝ)) (fun x y ↦ ?_)
    (fun _ _ ha hb ↦ by
      convert ha.fun_add hb using 1
      · ext t; simp [map_add]
      · simp [map_add])
    (fun c _ ha ↦ by
      convert ha.const_mul c using 1
      · ext t; simp [map_smul]
      · simp [map_smul]) r
  have hd := ((hasDerivAt_dual_adN α n x t₀).fun_mul (hasDerivAt_dual_adN β n y t₀)).fun_sub
    ((hasDerivAt_dual_adN α n y t₀).fun_mul (hasDerivAt_dual_adN β n x t₀))
  convert hd using 1
  · ext t; simp; ring
  · simp; ring

private lemma hasDerivAt_groupOneCocycle_expS
    {P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    {ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hP : IsGroupOneCocycle P) (hd : HasInfinitesimalCocycle P ξ)
    (g : FlatLieGroup k₀ l₀ m Λ) (s : Fin k₀ → ℝ)
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (P (g * expS (t • s))))
      (pairWedge2 α β (adWedge2Group (g * expS (t₀ • s)) (ξ (sToAlg s)))) t₀ := by
  set k := g * expS (t₀ • s)
  have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).fun_sub (hasDerivAt_const t₀ t₀)
  have h0 := hd.1 s (α ∘ₗ AdGroup k) (β ∘ₗ AdGroup k)
  rw [← sub_self t₀] at h0
  have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t - t₀) t₀ h0 hsub
  convert (hasDerivAt_const t₀ (pairWedge2 α β (P k))).fun_add hcomp using 1
  · ext t
    have hmul : g * expS (t • s) = k * expS ((t - t₀) • s) := by
      rw [mul_assoc, ← expS_add, ← add_smul, add_sub_cancel]
    rw [hmul, hP k, map_add, pairWedge2_adWedge2Group]; rfl
  · rw [zero_add, mul_one, pairWedge2_adWedge2Group]

private lemma hasDerivAt_groupOneCocycle_expN
    {P : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    {ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hP : IsGroupOneCocycle P) (hd : HasInfinitesimalCocycle P ξ)
    (g : FlatLieGroup k₀ l₀ m Λ) (n : (Fin l₀ → ℝ) × (Fin m → ℝ × ℝ))
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pairWedge2 α β (P (g * expN (t • n))))
      (pairWedge2 α β (adWedge2Group (g * expN (t₀ • n)) (ξ (nToAlg n)))) t₀ := by
  set k := g * expN (t₀ • n)
  have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).fun_sub (hasDerivAt_const t₀ t₀)
  have h0 := hd.2 n (α ∘ₗ AdGroup k) (β ∘ₗ AdGroup k)
  rw [← sub_self t₀] at h0
  have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t - t₀) t₀ h0 hsub
  convert (hasDerivAt_const t₀ (pairWedge2 α β (P k))).fun_add hcomp using 1
  · ext t
    have hmul : g * expN (t • n) = k * expN ((t - t₀) • n) := by
      rw [mul_assoc, ← expN_add, ← add_smul, add_sub_cancel]
    rw [hmul, hP k, map_add, pairWedge2_adWedge2Group]; rfl
  · rw [zero_add, mul_one, pairWedge2_adWedge2Group]

/-- Uniqueness of integration on `G = S ⋉ N`: any two group `1`-cocycles with the same
infinitesimal differential `d_e P = ξ` coincide identically on `G`. -/
theorem groupOneCocycle_unique
    {ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    {P₁ P₂ : FlatLieGroup k₀ l₀ m Λ → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h1 : IsGroupOneCocycle P₁) (hd1 : HasInfinitesimalCocycle P₁ ξ)
    (h2 : IsGroupOneCocycle P₂) (hd2 : HasInfinitesimalCocycle P₂ ξ) :
    P₁ = P₂ := by
  have hS : ∀ g s, P₁ (g * expS s) - P₂ (g * expS s) = P₁ g - P₂ g := fun g s ↦ by
    apply wedge2_ext_pairWedge2; intro α β
    let φ : ℝ → ℝ := fun t ↦ pairWedge2 α β (P₁ (g * expS (t • s)) - P₂ (g * expS (t • s)))
    have hφ : ∀ t, HasDerivAt φ 0 t := fun t ↦ by
      convert (hasDerivAt_groupOneCocycle_expS h1 hd1 g s α β t).fun_sub
        (hasDerivAt_groupOneCocycle_expS h2 hd2 g s α β t) using 1
      · ext u; simp [φ, map_sub]
      · simp
    simpa [φ] using is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt)
      (fun t ↦ (hφ t).deriv) 1 0
  have hN : ∀ g n, P₁ (g * expN n) - P₂ (g * expN n) = P₁ g - P₂ g := fun g n ↦ by
    apply wedge2_ext_pairWedge2; intro α β
    let φ : ℝ → ℝ := fun t ↦ pairWedge2 α β (P₁ (g * expN (t • n)) - P₂ (g * expN (t • n)))
    have hφ : ∀ t, HasDerivAt φ 0 t := fun t ↦ by
      convert (hasDerivAt_groupOneCocycle_expN h1 hd1 g n α β t).fun_sub
        (hasDerivAt_groupOneCocycle_expN h2 hd2 g n α β t) using 1
      · ext u; simp [φ, map_sub]
      · simp
    simpa [φ] using is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt)
      (fun t ↦ (hφ t).deriv) 1 0
  funext g
  refine sub_eq_zero.mp ?_
  calc P₁ g - P₂ g
      = P₁ (expS g.sPart * expN (g.zPart, g.uPart)) -
          P₂ (expS g.sPart * expN (g.zPart, g.uPart)) := by rw [expS_mul_expN]
    _ = P₁ (1 * expS g.sPart) - P₂ (1 * expS g.sPart) := by rw [hN, one_mul]
    _ = P₁ 1 - P₂ 1 := hS 1 g.sPart
    _ = 0 := by rw [isGroupOneCocycle_one h1, isGroupOneCocycle_one h2, sub_self]

/-- Every `ad`-invariant bivector `r ∈ (⋀^2 g)^g` is fixed by the global adjoint action `Ad_g`. -/
theorem adWedge2Group_eq_self_of_mem_invariantWedge2
    {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hr : r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (g : FlatLieGroup k₀ l₀ m Λ) :
    adWedge2Group g r = r := by
  rw [mem_invariantWedge2_iff] at hr
  have hN : ∀ n, adWedge2Group (expN (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) n) r = r := fun n ↦ by
    rw [adWedge2Group_expN_eq, hr (nToAlg n), map_zero, smul_zero, add_zero, add_zero]
  have hS : ∀ s, adWedge2Group (expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) s) r = r := fun s ↦ by
    apply wedge2_ext_pairWedge2; intro α β
    let φ : ℝ → ℝ := fun t ↦ pairWedge2 α β (adWedge2Group (expS (t • s)) r)
    have hφ : ∀ t, HasDerivAt φ 0 t := fun t ↦ by
      have hcomm : adWedge2 (R := ℝ) (sToAlg (l₀ := l₀) (Λ := Λ) s)
          (adWedge2Group (expS (t • s)) r) = 0 := by
        have hfix : AdGroup (expS (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ) (t • s))
            (sToAlg (l₀ := l₀) (Λ := Λ) s) = sToAlg (l₀ := l₀) (Λ := Λ) s := by simp
        rw [← hfix, ← adWedge2Group_comm_adWedge2, hr (sToAlg (l₀ := l₀) (Λ := Λ) s), map_zero]
      simpa [φ, hcomm] using hasDerivAt_pairWedge2_adWedge2Group_expS α β s r t
    simpa [φ] using is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt)
      (fun t ↦ (hφ t).deriv) 1 0
  rw [← expS_mul_expN g, adWedge2Group_mul_apply, hN, hS]

end GroupCocycles

end Papers.arxiv_2310_12966
