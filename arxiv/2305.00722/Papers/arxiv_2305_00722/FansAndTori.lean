module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2305_00722.SimDiag

import Mathlib.GroupTheory.Index

/-!
# Root Tori, $M$-Fans, and the Minimal Root Torus

Formalization of Section 2 (`\label{sec2}`, lines 191–260) of Emmanuel Breuillard's exposition of
Jordan's theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ (`arXiv:2305.00722`), proved
under standard Lean axioms:

1. **Root tori**: `diagonalRootTorus`, `IsRootTorus`, invariance under conjugation, commutativity,
   simultaneous diagonalizability, and the explicit $6 \times 6$ example `isRootTorus_example_six`.
2. **$M$-fans and maximal $M$-fans**: `ratioSet`, `IsMFan`, `IsMaximalMFan`, monotonicity in $M$,
   conjugation invariance, simultaneous diagonalizability, and `isMFan_scalarSubgroup`.
3. **Coordinate-free minimal root torus $S_F$**: `minimalRootTorus`, minimality among all root
   tori containing $F$, conjugation equivariance, normalizer preservation
   (`remark6_normalizer_minimalRootTorus`), and preservation under intersection with $G$
   (`inf_minimalRootTorus_isMFan`, `IsMaximalMFan.eq_inf_minimalRootTorus`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00722

open Matrix

/-! ### 1. Conjugation and diagonal matrix helpers -/

section ConjAndDiag

variable {n : ℕ} {K : Type*} [Field K]

@[simp] theorem conjSubgroup_one (H : Subgroup (GL (Fin n) K)) : conjSubgroup 1 H = H := by
  ext x; simp

theorem conjSubgroup_mul (P Q : GL (Fin n) K) (H : Subgroup (GL (Fin n) K)) :
    conjSubgroup (P * Q) H = conjSubgroup P (conjSubgroup Q H) := by
  ext x; simp [mul_assoc]

@[simp] theorem conjSubgroup_inv_conjSubgroup (P : GL (Fin n) K) (H : Subgroup (GL (Fin n) K)) :
    conjSubgroup P⁻¹ (conjSubgroup P H) = H := by
  rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

@[simp] theorem conjSubgroup_conjSubgroup_inv (P : GL (Fin n) K) (H : Subgroup (GL (Fin n) K)) :
    conjSubgroup P (conjSubgroup P⁻¹ H) = H := by
  rw [← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]

theorem conjSubgroup_mono (P : GL (Fin n) K) {H₁ H₂ : Subgroup (GL (Fin n) K)} (h : H₁ ≤ H₂) :
    conjSubgroup P H₁ ≤ conjSubgroup P H₂ :=
  fun _ hx ↦ mem_conjSubgroup_iff.mpr (h (mem_conjSubgroup_iff.mp hx))

theorem conjSubgroup_inf (P : GL (Fin n) K) (H₁ H₂ : Subgroup (GL (Fin n) K)) :
    conjSubgroup P (H₁ ⊓ H₂) = conjSubgroup P H₁ ⊓ conjSubgroup P H₂ := by ext x; simp

theorem glDiagonal_injective : Function.Injective (glDiagonal : (Fin n → Kˣ) → GL (Fin n) K) := by
  intro a b hab
  ext i
  have hii : (glDiagonal a : Matrix (Fin n) (Fin n) K) i i =
      (glDiagonal b : Matrix (Fin n) (Fin n) K) i i :=
    congrFun (congrFun (congrArg (Units.val : GL (Fin n) K → Matrix (Fin n) (Fin n) K) hab) i) i
  simpa using hii

private lemma row_exists_ne_zero_of_gl (g : GL (Fin n) K) (i : Fin n) :
    ∃ j : Fin n, (g : Matrix (Fin n) (Fin n) K) i j ≠ 0 := by
  by_contra hall
  push Not at hall
  have hrow : (g : Matrix (Fin n) (Fin n) K) i = 0 := funext hall
  have h1 : ((g : Matrix (Fin n) (Fin n) K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) i i = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [Matrix.mul_apply, hrow] at h1
  simp at h1

end ConjAndDiag

/-! ### 2. Root tori -/

section RootTori

variable {n : ℕ} {K : Type*} [Field K]

/-- The diagonal root torus defined by a set of index equalities `R : Set (Fin n × Fin n)`:
the subgroup of diagonal matrices `glDiagonal a` satisfying `a i = a j` for all `(i, j) ∈ R`. -/
def diagonalRootTorus (R : Set (Fin n × Fin n)) : Subgroup (GL (Fin n) K) where
  carrier := {g : GL (Fin n) K | ∃ a : Fin n → Kˣ, g = glDiagonal a ∧ ∀ p ∈ R, a p.1 = a p.2}
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine ⟨a * b, glDiagonal_mul a b, fun p hp ↦ ?_⟩
    simp [ha p hp, hb p hp]
  one_mem' := ⟨1, glDiagonal_one.symm, fun _ _ ↦ rfl⟩
  inv_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    refine ⟨a⁻¹, glDiagonal_inv a, fun p hp ↦ ?_⟩
    simp [ha p hp]

/-- Definitional unfolding of `diagonalRootTorus`. -/
theorem diagonalRootTorus_def (R : Set (Fin n × Fin n)) :
    (diagonalRootTorus (K := K) R : Set (GL (Fin n) K)) =
      {g : GL (Fin n) K | ∃ a : Fin n → Kˣ, g = glDiagonal a ∧ ∀ p ∈ R, a p.1 = a p.2} :=
  rfl

@[simp]
theorem mem_diagonalRootTorus_iff {R : Set (Fin n × Fin n)} {g : GL (Fin n) K} :
    g ∈ diagonalRootTorus R ↔ ∃ a : Fin n → Kˣ, g = glDiagonal a ∧ ∀ p ∈ R, a p.1 = a p.2 :=
  Iff.rfl

theorem glDiagonal_mem_diagonalRootTorus_iff {R : Set (Fin n × Fin n)} {a : Fin n → Kˣ} :
    glDiagonal a ∈ diagonalRootTorus R ↔ ∀ p ∈ R, a p.1 = a p.2 := by
  refine ⟨?_, fun h ↦ ⟨a, rfl, h⟩⟩
  rintro ⟨b, hb, hR⟩
  obtain rfl := glDiagonal_injective hb
  exact hR

theorem diagonalRootTorus_anti {R₁ R₂ : Set (Fin n × Fin n)} (h : R₁ ⊆ R₂) :
    diagonalRootTorus (K := K) R₂ ≤ diagonalRootTorus R₁ := by
  rintro _ ⟨a, rfl, ha⟩
  exact ⟨a, rfl, fun p hp ↦ ha p (h hp)⟩

theorem diagonalRootTorus_inf (R₁ R₂ : Set (Fin n × Fin n)) :
    diagonalRootTorus (K := K) R₁ ⊓ diagonalRootTorus R₂ = diagonalRootTorus (R₁ ∪ R₂) := by
  ext g
  simp only [Subgroup.mem_inf, mem_diagonalRootTorus_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl, h₁⟩, ⟨b, hb, h₂⟩⟩
    obtain rfl := glDiagonal_injective hb
    exact ⟨a, rfl, fun p hp ↦ hp.elim (h₁ p) (h₂ p)⟩
  · rintro ⟨a, rfl, h⟩
    exact ⟨⟨a, rfl, fun p hp ↦ h p (Or.inl hp)⟩, ⟨a, rfl, fun p hp ↦ h p (Or.inr hp)⟩⟩

/-- A root torus in `GL (Fin n) K` is a subgroup conjugate to `diagonalRootTorus R` for some
set of index pairs `R : Set (Fin n × Fin n)`. -/
def IsRootTorus (S : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ (g : GL (Fin n) K) (R : Set (Fin n × Fin n)), conjSubgroup g S = diagonalRootTorus R

/-- Definitional unfolding of `IsRootTorus`. -/
theorem isRootTorus_def (S : Subgroup (GL (Fin n) K)) :
    IsRootTorus S =
      ∃ (g : GL (Fin n) K) (R : Set (Fin n × Fin n)), conjSubgroup g S = diagonalRootTorus R :=
  rfl

/-- Every `diagonalRootTorus R` is a root torus. -/
theorem isRootTorus_diagonalRootTorus (R : Set (Fin n × Fin n)) :
    IsRootTorus (diagonalRootTorus (K := K) R) :=
  ⟨1, R, conjSubgroup_one (diagonalRootTorus (K := K) R)⟩

/-- Conjugating a root torus produces a root torus. -/
theorem IsRootTorus.conj {S : Subgroup (GL (Fin n) K)} (hS : IsRootTorus S)
    (h : GL (Fin n) K) : IsRootTorus (conjSubgroup h S) := by
  obtain ⟨g, R, hgR⟩ := hS
  refine ⟨g * h⁻¹, R, ?_⟩
  rw [conjSubgroup_mul, conjSubgroup_inv_conjSubgroup, hgR]

/-- Every root torus is abelian. -/
theorem IsRootTorus.isMulCommutative {S : Subgroup (GL (Fin n) K)} (hS : IsRootTorus S) :
    IsMulCommutative S := by
  obtain ⟨g, R, hgR⟩ := hS
  have hdiag_comm : IsMulCommutative (diagonalRootTorus (K := K) R) := by
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    obtain ⟨a, ha, _⟩ := x.2
    obtain ⟨b, hb, _⟩ := y.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ha, hb, glDiagonal_mul, mul_comm a b, ← glDiagonal_mul]
  rw [← hgR] at hdiag_comm
  have hequiv : S ≃* conjSubgroup g S :=
    S.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  exact ⟨⟨fun x y ↦ hequiv.injective (by
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm (hequiv x) (hequiv y))⟩⟩

/-- Every root torus is simultaneously diagonalizable. -/
theorem IsRootTorus.isSimultaneouslyDiagonalizable {S : Subgroup (GL (Fin n) K)}
    (hS : IsRootTorus S) : IsSimultaneouslyDiagonalizable (S : Set (GL (Fin n) K)) := by
  classical
  obtain ⟨g, R, hgR⟩ := hS
  have hex : ∀ s : S, ∃ a : Fin n → Kˣ, g * s.1 * g⁻¹ = glDiagonal a := by
    intro s
    have hs : g * s.1 * g⁻¹ ∈ diagonalRootTorus R := by
      rw [← hgR, mem_conjSubgroup_iff]; simp [mul_assoc, s.2]
    obtain ⟨a, ha, _⟩ := hs
    exact ⟨a, ha⟩
  choose d hd using hex
  refine ⟨g⁻¹, fun s ↦ if hs : s ∈ S then d ⟨s, hs⟩ else 1, fun s hs ↦ ?_⟩
  change g⁻¹⁻¹ * s * g⁻¹ = glDiagonal (if hs : s ∈ S then d ⟨s, hs⟩ else 1)
  split_ifs with h
  · rw [inv_inv]; exact hd ⟨s, hs⟩
  · exact absurd hs h

end RootTori

section ExampleSix

/-- The explicit diagonal subgroup `{diag(a₁, ..., a₆) | a₁ = a₂, a₅ = a₆}` of `GL (Fin 6) K`. -/
def exampleRootTorusSix (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  diagonalRootTorus {((0 : Fin 6), (1 : Fin 6)), ((4 : Fin 6), (5 : Fin 6))}

@[simp]
theorem mem_exampleRootTorusSix_iff {K : Type*} [Field K] {g : GL (Fin 6) K} :
    g ∈ exampleRootTorusSix K ↔
      ∃ a : Fin 6 → Kˣ, g = glDiagonal a ∧ a 0 = a 1 ∧ a 4 = a 5 := by
  simp only [exampleRootTorusSix, mem_diagonalRootTorus_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- The subgroup `{diag(a₁, ..., a₆) | a₁ = a₂, a₅ = a₆}` in `GL (Fin 6) K` is a root torus. -/
theorem isRootTorus_example_six (K : Type*) [Field K] :
    IsRootTorus (exampleRootTorusSix K) :=
  isRootTorus_diagonalRootTorus _

end ExampleSix

/-! ### 3. $M$-fans and maximal $M$-fans -/

section MFans

variable {n : ℕ} {K : Type*} [Field K]

/-- The set of eigenvalue ratios `a i / a j` achieved by diagonal elements `glDiagonal a ∈ H`. -/
def ratioSet (H : Subgroup (GL (Fin n) K)) (i j : Fin n) : Set Kˣ :=
  {r : Kˣ | ∃ a : Fin n → Kˣ, glDiagonal a ∈ H ∧ r = a i / a j}

/-- Definitional unfolding of `ratioSet`. -/
theorem ratioSet_def (H : Subgroup (GL (Fin n) K)) (i j : Fin n) :
    ratioSet H i j = {r : Kˣ | ∃ a : Fin n → Kˣ, glDiagonal a ∈ H ∧ r = a i / a j} :=
  rfl

@[simp]
theorem mem_ratioSet_iff {H : Subgroup (GL (Fin n) K)} {i j : Fin n} {r : Kˣ} :
    r ∈ ratioSet H i j ↔ ∃ a : Fin n → Kˣ, glDiagonal a ∈ H ∧ r = a i / a j :=
  Iff.rfl

theorem one_mem_ratioSet (H : Subgroup (GL (Fin n) K)) (i j : Fin n) :
    (1 : Kˣ) ∈ ratioSet H i j :=
  ⟨1, by simp, by simp⟩

@[simp]
theorem ratioSet_self (H : Subgroup (GL (Fin n) K)) (i : Fin n) :
    ratioSet H i i = {1} := by
  ext r
  simp only [mem_ratioSet_iff, div_self', Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨1, by simp, h⟩⟩

theorem ratioSet_mono {H₁ H₂ : Subgroup (GL (Fin n) K)} (h : H₁ ≤ H₂) (i j : Fin n) :
    ratioSet H₁ i j ⊆ ratioSet H₂ i j := by
  rintro r ⟨a, ha, rfl⟩
  exact ⟨a, h ha, rfl⟩

theorem ratioSet_finite (H : Subgroup (GL (Fin n) K)) [Finite H] (i j : Fin n) :
    (ratioSet H i j).Finite := by
  let D := {a : Fin n → Kˣ // glDiagonal a ∈ H}
  have hD_fin : Finite D :=
    Finite.of_injective (fun a : D ↦ (⟨glDiagonal a.1, a.2⟩ : H))
      fun a b h ↦ Subtype.ext (glDiagonal_injective (congrArg Subtype.val h))
  have hsub : ratioSet H i j ⊆ Set.range (fun a : D ↦ a.1 i / a.1 j) := by
    rintro r ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  exact (Set.finite_range _).subset hsub

theorem two_le_ncard_ratioSet_of_ne_singleton {H : Subgroup (GL (Fin n) K)} [Finite H]
    {i j : Fin n} (hne : ratioSet H i j ≠ {1}) :
    2 ≤ (ratioSet H i j).ncard := by
  have h1 : (1 : Kˣ) ∈ ratioSet H i j := one_mem_ratioSet H i j
  have hex : ∃ r ∈ ratioSet H i j, r ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    ext r
    exact ⟨fun hr ↦ Set.mem_singleton_iff.mpr (hall r hr),
      fun hr ↦ Set.mem_singleton_iff.mp hr ▸ h1⟩
  obtain ⟨r, hr, hr1⟩ := hex
  have hpair : ({1, r} : Set Kˣ) ⊆ ratioSet H i j := by
    intro x hx; rcases hx with rfl | rfl <;> assumption
  calc 2 = ({1, r} : Set Kˣ).ncard := (Set.ncard_pair hr1.symm).symm
    _ ≤ (ratioSet H i j).ncard := Set.ncard_le_ncard hpair (ratioSet_finite H i j)

/-- Conjugating one diagonal subgroup into another permutes the coordinate pairs of `ratioSet`. -/
theorem ratioSet_eq_of_conj_diagonal {H₁ H₂ : Subgroup (GL (Fin n) K)} {P : GL (Fin n) K}
    (hconj : conjSubgroup P H₁ = H₂)
    (hdiag₁ : ∀ h ∈ H₁, ∃ a : Fin n → Kˣ, h = glDiagonal a)
    (hdiag₂ : ∀ h ∈ H₂, ∃ b : Fin n → Kˣ, h = glDiagonal b)
    (i j : Fin n) :
    ∃ i' j' : Fin n, ratioSet H₂ i j = ratioSet H₁ i' j' := by
  obtain ⟨i', hi'⟩ := row_exists_ne_zero_of_gl P i
  obtain ⟨j', hj'⟩ := row_exists_ne_zero_of_gl P j
  refine ⟨i', j', ?_⟩
  have hrel : ∀ (a b : Fin n → Kˣ), P * glDiagonal a * P⁻¹ = glDiagonal b →
      b i = a i' ∧ b j = a j' := by
    intro a b hab
    have hab' : glDiagonal b * P = P * glDiagonal a := by
      calc glDiagonal b * P = (P * glDiagonal a * P⁻¹) * P := by rw [hab]
        _ = P * glDiagonal a := by group
    have hmat := congrArg Units.val hab'
    have h1 := congrFun (congrFun hmat i) i'
    have h2 := congrFun (congrFun hmat j) j'
    simp only [Units.val_mul, coe_glDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1 h2
    rw [mul_comm (P i i')] at h1
    rw [mul_comm (P j j')] at h2
    exact ⟨Units.ext (mul_right_cancel₀ hi' h1), Units.ext (mul_right_cancel₀ hj' h2)⟩
  ext r
  simp only [mem_ratioSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hbH₂, rfl⟩
    have hconj_mem : P⁻¹ * glDiagonal b * P ∈ H₁ := by
      rw [← mem_conjSubgroup_iff, hconj]; exact hbH₂
    obtain ⟨a, ha⟩ := hdiag₁ _ hconj_mem
    have hab : P * glDiagonal a * P⁻¹ = glDiagonal b := by
      rw [← ha]; group
    obtain ⟨hbi, hbj⟩ := hrel a b hab
    rw [hbi, hbj]
    exact ⟨a, ha ▸ hconj_mem, rfl⟩
  · rintro ⟨a, haH₁, rfl⟩
    have hconj_mem : P * glDiagonal a * P⁻¹ ∈ H₂ := by
      rw [← hconj, mem_conjSubgroup_iff]; simp [mul_assoc, haH₁]
    obtain ⟨b, hb⟩ := hdiag₂ _ hconj_mem
    obtain ⟨hbi, hbj⟩ := hrel a b hb
    rw [← hbi, ← hbj]
    exact ⟨b, hb ▸ hconj_mem, rfl⟩

/-- A subgroup `F ≤ GL (Fin n) K` is an `M`-fan (`M ≥ 2`) if it is conjugate to a subgroup of
diagonal matrices such that for every pair `(i, j)`, the set of ratios `a i / a j` is either
`{1}` or has cardinality at least `M`. -/
def IsMFan (M : ℕ) (F : Subgroup (GL (Fin n) K)) : Prop :=
  2 ≤ M ∧ ∃ g : GL (Fin n) K,
    (∀ f ∈ conjSubgroup g F, ∃ a : Fin n → Kˣ, f = glDiagonal a) ∧
    ∀ i j : Fin n, ratioSet (conjSubgroup g F) i j = {1} ∨
      M ≤ (ratioSet (conjSubgroup g F) i j).ncard

/-- Definitional unfolding of `IsMFan`. -/
theorem isMFan_def (M : ℕ) (F : Subgroup (GL (Fin n) K)) :
    IsMFan M F = (2 ≤ M ∧ ∃ g : GL (Fin n) K,
      (∀ f ∈ conjSubgroup g F, ∃ a : Fin n → Kˣ, f = glDiagonal a) ∧
      ∀ i j : Fin n, ratioSet (conjSubgroup g F) i j = {1} ∨
        M ≤ (ratioSet (conjSubgroup g F) i j).ncard) :=
  rfl

theorem IsMFan.two_le {M : ℕ} {F : Subgroup (GL (Fin n) K)} (hF : IsMFan M F) : 2 ≤ M :=
  hF.1

/-- Conjugating an `M`-fan produces an `M`-fan. -/
theorem IsMFan.conj {M : ℕ} {F : Subgroup (GL (Fin n) K)} (hF : IsMFan M F)
    (h : GL (Fin n) K) : IsMFan M (conjSubgroup h F) := by
  obtain ⟨hM, g, hdiag, hrat⟩ := hF
  refine ⟨hM, g * h⁻¹, ?_⟩
  have hconj : conjSubgroup (g * h⁻¹) (conjSubgroup h F) = conjSubgroup g F := by
    rw [conjSubgroup_mul, conjSubgroup_inv_conjSubgroup]
  rw [hconj]
  exact ⟨hdiag, hrat⟩

/-- An `M'`-fan is an `M`-fan whenever `2 ≤ M ≤ M'`. -/
theorem IsMFan.mono_le {M M' : ℕ} {F : Subgroup (GL (Fin n) K)} (hM : 2 ≤ M)
    (hMM' : M ≤ M') (hF : IsMFan M' F) : IsMFan M F := by
  obtain ⟨_, g, hdiag, hrat⟩ := hF
  refine ⟨hM, g, hdiag, fun i j ↦ ?_⟩
  rcases hrat i j with h1 | hcard
  · exact Or.inl h1
  · exact Or.inr (hMM'.trans hcard)

/-- Every `M`-fan is simultaneously diagonalizable. -/
theorem IsMFan.isSimultaneouslyDiagonalizable {M : ℕ} {F : Subgroup (GL (Fin n) K)}
    (hF : IsMFan M F) : IsSimultaneouslyDiagonalizable (F : Set (GL (Fin n) K)) := by
  classical
  obtain ⟨_, g, hdiag, _⟩ := hF
  have hex : ∀ f : F, ∃ a : Fin n → Kˣ, g * f.1 * g⁻¹ = glDiagonal a := by
    intro f
    have hf : g * f.1 * g⁻¹ ∈ conjSubgroup g F := by
      rw [mem_conjSubgroup_iff]; simp [mul_assoc, f.2]
    exact hdiag _ hf
  choose d hd using hex
  refine ⟨g⁻¹, fun f ↦ if hf : f ∈ F then d ⟨f, hf⟩ else 1, fun f hf ↦ ?_⟩
  change g⁻¹⁻¹ * f * g⁻¹ = glDiagonal (if hf : f ∈ F then d ⟨f, hf⟩ else 1)
  split_ifs with h
  · rw [inv_inv]
    exact hd ⟨f, h⟩
  · exact absurd hf h

/-- Every `M`-fan is abelian. -/
theorem IsMFan.isMulCommutative {M : ℕ} {F : Subgroup (GL (Fin n) K)}
    (hF : IsMFan M F) : IsMulCommutative F := by
  obtain ⟨_, g, hdiag, _⟩ := hF
  have hconj_comm : IsMulCommutative (conjSubgroup g F) := by
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    obtain ⟨a, ha⟩ := hdiag x.1 x.2
    obtain ⟨b, hb⟩ := hdiag y.1 y.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ha, hb, glDiagonal_mul, mul_comm a b, ← glDiagonal_mul]
  have hequiv : F ≃* conjSubgroup g F :=
    F.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  exact ⟨⟨fun x y ↦ hequiv.injective (by
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm (hequiv x) (hequiv y))⟩⟩

/-- If an `M`-fan `F` already consists of diagonal matrices, its ratio sets in the standard basis
satisfy the `M`-fan dichotomy. -/
theorem IsMFan.forall_ratioSet_of_diagonal {M : ℕ} {F : Subgroup (GL (Fin n) K)}
    (hF : IsMFan M F) (hdiag : ∀ f ∈ F, ∃ a : Fin n → Kˣ, f = glDiagonal a) (i j : Fin n) :
    ratioSet F i j = {1} ∨ M ≤ (ratioSet F i j).ncard := by
  obtain ⟨_, g, hdiag_g, hrat_g⟩ := hF
  obtain ⟨i', j', hreq⟩ :=
    ratioSet_eq_of_conj_diagonal (conjSubgroup_inv_conjSubgroup g F) hdiag_g hdiag i j
  rw [hreq]
  exact hrat_g i' j'

/-- The scalar subgroup `Φ = scalarSubgroup G` is an `M`-fan for every `M ≥ 2`. -/
theorem isMFan_scalarSubgroup {M : ℕ} (hM : 2 ≤ M) (G : Subgroup (GL (Fin n) K)) :
    IsMFan M (scalarSubgroup G) := by
  refine ⟨hM, 1, ?_, ?_⟩
  · intro f hf
    rw [conjSubgroup_one, mem_scalarSubgroup_iff] at hf
    obtain ⟨⟨c, rfl⟩, _⟩ := hf
    exact ⟨fun _ ↦ c, (glDiagonal_const c).symm⟩
  · intro i j
    left
    ext r
    simp only [conjSubgroup_one, mem_ratioSet_iff, mem_scalarSubgroup_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨1, ⟨⟨1, by simp⟩, by simp⟩, by simp [hr]⟩⟩
    rintro ⟨a, ⟨⟨c, hc⟩, _⟩, rfl⟩
    have ha_eq : a = fun _ ↦ c := glDiagonal_injective (hc.symm.trans (glDiagonal_const c).symm)
    simp [ha_eq]

/-- A subgroup `F ≤ G` is a maximal `M`-fan in `G` if `IsMFan M F` and no strictly larger
subgroup `F' ≤ G` is an `M`-fan. -/
def IsMaximalMFan (M : ℕ) (G F : Subgroup (GL (Fin n) K)) : Prop :=
  F ≤ G ∧ IsMFan M F ∧ ∀ F' ≤ G, IsMFan M F' → F ≤ F' → F = F'

/-- Definitional unfolding of `IsMaximalMFan`. -/
theorem isMaximalMFan_def (M : ℕ) (G F : Subgroup (GL (Fin n) K)) :
    IsMaximalMFan M G F =
      (F ≤ G ∧ IsMFan M F ∧ ∀ F' ≤ G, IsMFan M F' → F ≤ F' → F = F') :=
  rfl

end MFans

/-! ### 4. Coordinate-free minimal root torus $S_F$ -/

section MinimalRootTorus

variable {n : ℕ} {K : Type*} [Field K]

/-- The basis-independent minimal root torus `S_F` associated to `F ≤ GL (Fin n) K`:
the subgroup of elements `s : GL (Fin n) K` acting as a scalar on every joint eigenvector
of `F`. -/
def minimalRootTorus (F : Subgroup (GL (Fin n) K)) : Subgroup (GL (Fin n) K) where
  carrier := {s : GL (Fin n) K | ∀ v : Fin n → K,
    (∃ χ : F → K, ∀ f : F, (f.1 : Matrix (Fin n) (Fin n) K) *ᵥ v = χ f • v) →
    ∃ c : K, (s : Matrix (Fin n) (Fin n) K) *ᵥ v = c • v}
  mul_mem' := by
    intro s₁ s₂ hs₁ hs₂ v hv
    obtain ⟨c₁, hc₁⟩ := hs₁ v hv
    obtain ⟨c₂, hc₂⟩ := hs₂ v hv
    refine ⟨c₁ * c₂, ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hc₂, Matrix.mulVec_smul, hc₁, smul_smul,
      mul_comm c₂ c₁]
  one_mem' := fun v _ ↦ ⟨1, by simp⟩
  inv_mem' := by
    intro s hs v hv
    obtain ⟨c, hc⟩ := hs v hv
    have hinv_s :
        (↑s⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ ((s : Matrix (Fin n) (Fin n) K) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp
    rw [hc, Matrix.mulVec_smul] at hinv_s
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hinv_s
      exact ⟨0, by simp [← hinv_s]⟩
    · refine ⟨c⁻¹, ?_⟩
      have h1 := congrArg (c⁻¹ • ·) hinv_s
      simpa [smul_smul, inv_mul_cancel₀ hc0] using h1

/-- Definitional unfolding of `minimalRootTorus`. -/
theorem minimalRootTorus_def (F : Subgroup (GL (Fin n) K)) :
    (minimalRootTorus F : Set (GL (Fin n) K)) =
      {s : GL (Fin n) K | ∀ v : Fin n → K,
        (∃ χ : F → K, ∀ f : F, (f.1 : Matrix (Fin n) (Fin n) K) *ᵥ v = χ f • v) →
        ∃ c : K, (s : Matrix (Fin n) (Fin n) K) *ᵥ v = c • v} :=
  rfl

@[simp]
theorem mem_minimalRootTorus_iff {F : Subgroup (GL (Fin n) K)} {s : GL (Fin n) K} :
    s ∈ minimalRootTorus F ↔ ∀ v : Fin n → K,
      (∃ χ : F → K, ∀ f : F, (f.1 : Matrix (Fin n) (Fin n) K) *ᵥ v = χ f • v) →
      ∃ c : K, (s : Matrix (Fin n) (Fin n) K) *ᵥ v = c • v :=
  Iff.rfl

/-- Every subgroup `F` is contained in `minimalRootTorus F`. -/
theorem le_minimalRootTorus (F : Subgroup (GL (Fin n) K)) : F ≤ minimalRootTorus F := by
  rintro f hf v ⟨χ, hχ⟩
  exact ⟨χ ⟨f, hf⟩, hχ ⟨f, hf⟩⟩

/-- `minimalRootTorus` is monotone with respect to subgroup inclusion. -/
theorem minimalRootTorus_mono {F₁ F₂ : Subgroup (GL (Fin n) K)} (h : F₁ ≤ F₂) :
    minimalRootTorus F₁ ≤ minimalRootTorus F₂ := by
  intro s hs v ⟨χ, hχ⟩
  exact hs v ⟨fun f ↦ χ ⟨f.1, h f.2⟩, fun f ↦ hχ ⟨f.1, h f.2⟩⟩

/-- Conjugation commutes with `minimalRootTorus`. -/
theorem minimalRootTorus_conj (g : GL (Fin n) K) (F : Subgroup (GL (Fin n) K)) :
    minimalRootTorus (conjSubgroup g F) = conjSubgroup g (minimalRootTorus F) := by
  ext s
  simp only [mem_minimalRootTorus_iff, mem_conjSubgroup_iff]
  have hmul : ∀ (x : GL (Fin n) K) (w : Fin n → K),
      ((g⁻¹ * x * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w =
        (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
          ((x : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ w)) := by
    intro x w
    simp [Units.val_mul, Matrix.mulVec_mulVec, mul_assoc]
  have hginv : ∀ w : Fin n → K,
      (g : Matrix (Fin n) (Fin n) K) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp
  refine ⟨fun hs v ⟨χ, hχ⟩ ↦ ?_, fun hs w ⟨χ, hχ⟩ ↦ ?_⟩
  · have hgv : ∃ χ' : conjSubgroup g F → K, ∀ f' : conjSubgroup g F,
        (f'.1 : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) =
          χ' f' • ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
      refine ⟨fun f' ↦ χ ⟨g⁻¹ * f'.1 * g, mem_conjSubgroup_iff.mp f'.2⟩, fun f' ↦ ?_⟩
      have h1 := hχ ⟨g⁻¹ * f'.1 * g, mem_conjSubgroup_iff.mp f'.2⟩
      calc (f'.1 : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ v)
          = (g : Matrix (Fin n) (Fin n) K) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
              ((f'.1 : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ v))) :=
            (hginv _).symm
        _ = (g : Matrix (Fin n) (Fin n) K) *ᵥ
              (((g⁻¹ * f'.1 * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
            rw [hmul]
        _ = (g : Matrix (Fin n) (Fin n) K) *ᵥ
              (χ ⟨g⁻¹ * f'.1 * g, mem_conjSubgroup_iff.mp f'.2⟩ • v) := by rw [h1]
        _ = χ ⟨g⁻¹ * f'.1 * g, mem_conjSubgroup_iff.mp f'.2⟩ •
              ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) := Matrix.mulVec_smul _ _ _
    obtain ⟨c, hc⟩ := hs ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) hgv
    refine ⟨c, ?_⟩
    rw [hmul, hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec]
  · have hinvw : ∃ χ' : F → K, ∀ f : F,
        (f.1 : Matrix (Fin n) (Fin n) K) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w) =
          χ' f • ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w) := by
      refine ⟨fun f ↦ χ ⟨g * f.1 * g⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, f.2])⟩,
        fun f ↦ ?_⟩
      have h1 := hχ ⟨g * f.1 * g⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, f.2])⟩
      calc (f.1 : Matrix (Fin n) (Fin n) K) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w)
          = ((g⁻¹ * (g * f.1 * g⁻¹) * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
              ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w) := by
            congr 1; group
        _ = (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
              (((g * f.1 * g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w) := by
            rw [hmul, hginv]
        _ = (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
              (χ ⟨g * f.1 * g⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, f.2])⟩ • w) := by
            rw [h1]
        _ = χ ⟨g * f.1 * g⁻¹, mem_conjSubgroup_iff.mpr (by simp [mul_assoc, f.2])⟩ •
              ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w) := Matrix.mulVec_smul _ _ _
    obtain ⟨c, hc⟩ := hs ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w) hinvw
    refine ⟨c, ?_⟩
    calc (s : Matrix (Fin n) (Fin n) K) *ᵥ w
        = (g : Matrix (Fin n) (Fin n) K) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
            ((s : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ
              ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w)))) := by
          rw [hginv, hginv]
      _ = (g : Matrix (Fin n) (Fin n) K) *ᵥ
            (((g⁻¹ * s * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
              ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w)) := by
          rw [hmul]
      _ = (g : Matrix (Fin n) (Fin n) K) *ᵥ (c • ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w)) := by
          rw [hc]
      _ = c • w := by rw [Matrix.mulVec_smul, hginv]

/-- Explicit description of `minimalRootTorus F` when `F` consists of diagonal matrices. -/
theorem minimalRootTorus_eq_diagonalRootTorus_of_diagonal (F : Subgroup (GL (Fin n) K))
    (hdiag : ∀ f ∈ F, ∃ a : Fin n → Kˣ, f = glDiagonal a) :
    minimalRootTorus F =
      diagonalRootTorus
        {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ F → a p.1 = a p.2} := by
  classical
  let R : Set (Fin n × Fin n) :=
    {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ F → a p.1 = a p.2}
  ext s
  simp only [mem_minimalRootTorus_iff, mem_diagonalRootTorus_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨b, hsb, hbR⟩ v ⟨χ, hχ⟩ ↦ ?_⟩
  · have hbasis : ∀ i : Fin n, ∃ c : K,
        (s : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 = c • Pi.single i 1 := by
      intro i
      apply hs (Pi.single i 1)
      choose d hd using fun f : F ↦ hdiag f.1 f.2
      refine ⟨fun f ↦ (d f i : K), fun f ↦ ?_⟩
      rw [hd f, coe_glDiagonal]
      ext k
      rcases eq_or_ne k i with rfl | hki
      · simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, hki]
    choose c hc using hbasis
    have hs_mat : (s : Matrix (Fin n) (Fin n) K) = Matrix.diagonal c := by
      ext k i
      have hki := congrFun (hc i) k
      rcases eq_or_ne k i with rfl | hki'
      · simpa using hki
      · simpa [hki'] using hki
    have hdet_ne : ((s : Matrix (Fin n) (Fin n) K)).det ≠ 0 :=
      (Matrix.GeneralLinearGroup.det s).ne_zero
    rw [hs_mat, Matrix.det_diagonal] at hdet_ne
    let b : Fin n → Kˣ := fun i ↦ Units.mk0 (c i)
      fun hci0 ↦ hdet_ne (Finset.prod_eq_zero (Finset.mem_univ i) hci0)
    have hsb : s = glDiagonal b := Units.ext hs_mat
    refine ⟨b, hsb, fun p hp ↦ ?_⟩
    rcases eq_or_ne p.1 p.2 with h12 | h12
    · exact congrArg b h12
    · let v : Fin n → K := Pi.single p.1 1 + Pi.single p.2 1
      have hv_eig : ∃ χ : F → K, ∀ f : F, (f.1 : Matrix (Fin n) (Fin n) K) *ᵥ v = χ f • v := by
        choose d hd using fun f : F ↦ hdiag f.1 f.2
        refine ⟨fun f ↦ (d f p.1 : K), fun f ↦ ?_⟩
        have hp_eq : d f p.1 = d f p.2 := hp (d f) (hd f ▸ f.2)
        rw [hd f, coe_glDiagonal]
        ext k
        simp only [v, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne k p.1 with rfl | hk1
        · simp [h12]
        · rcases eq_or_ne k p.2 with rfl | hk2
          · simp [h12.symm, hp_eq]
          · simp [hk1, hk2]
      obtain ⟨c₀, hc₀⟩ := hs v hv_eig
      rw [hsb, coe_glDiagonal] at hc₀
      have h1 := congrFun hc₀ p.1
      have h2 := congrFun hc₀ p.2
      simp only [v, Matrix.mulVec_diagonal, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm, add_zero, zero_add, mul_one,
        Pi.smul_apply, smul_eq_mul] at h1 h2
      exact Units.ext (h1.trans h2.symm)
  · by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨(b i₀ : K), ?_⟩
      rw [hsb, coe_glDiagonal]
      ext j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hvj : v j = 0
      · simp [hvj]
      · have hij : (i₀, j) ∈ R := by
          intro a ha
          have h1 := congrFun (hχ ⟨glDiagonal a, ha⟩) i₀
          have h2 := congrFun (hχ ⟨glDiagonal a, ha⟩) j
          simp only [coe_glDiagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1 h2
          exact Units.ext ((mul_right_cancel₀ hi₀ h1).trans (mul_right_cancel₀ hvj h2).symm)
        rw [hbR (i₀, j) hij]

/-- If `F` is simultaneously diagonalizable, then `minimalRootTorus F` is a root torus. -/
theorem isRootTorus_minimalRootTorus {F : Subgroup (GL (Fin n) K)}
    (hF : IsSimultaneouslyDiagonalizable (F : Set (GL (Fin n) K))) :
    IsRootTorus (minimalRootTorus F) := by
  obtain ⟨P, d, hPd⟩ := hF
  have hdiag' : ∀ f' ∈ conjSubgroup P⁻¹ F, ∃ a : Fin n → Kˣ, f' = glDiagonal a := by
    intro f' hf'
    rw [mem_conjSubgroup_iff, inv_inv] at hf'
    refine ⟨d (P * f' * P⁻¹), ?_⟩
    simpa [mul_assoc] using hPd (P * f' * P⁻¹) hf'
  refine ⟨P⁻¹,
    {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ conjSubgroup P⁻¹ F → a p.1 = a p.2}, ?_⟩
  rw [← minimalRootTorus_conj]
  exact minimalRootTorus_eq_diagonalRootTorus_of_diagonal (conjSubgroup P⁻¹ F) hdiag'

/-- Every root torus `S` containing `F` contains `minimalRootTorus F`. -/
theorem minimalRootTorus_le_of_isRootTorus {F S : Subgroup (GL (Fin n) K)}
    (hS : IsRootTorus S) (hFS : F ≤ S) : minimalRootTorus F ≤ S := by
  obtain ⟨g, R, hgR⟩ := hS
  have hconj_FS : conjSubgroup g F ≤ diagonalRootTorus R := by
    rw [← hgR]; exact conjSubgroup_mono g hFS
  have hdiag' : ∀ f' ∈ conjSubgroup g F, ∃ a : Fin n → Kˣ, f' = glDiagonal a := by
    intro f' hf'
    obtain ⟨a, ha, _⟩ := hconj_FS hf'
    exact ⟨a, ha⟩
  have hR_sub : R ⊆
      {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ conjSubgroup g F → a p.1 = a p.2} := by
    intro p hp a ha
    obtain ⟨b, hb, hbR⟩ := hconj_FS ha
    obtain rfl := glDiagonal_injective hb
    exact hbR p hp
  have hle_conj : conjSubgroup g (minimalRootTorus F) ≤ conjSubgroup g S := by
    rw [← minimalRootTorus_conj, minimalRootTorus_eq_diagonalRootTorus_of_diagonal _ hdiag', hgR]
    exact diagonalRootTorus_anti hR_sub
  calc minimalRootTorus F = conjSubgroup g⁻¹ (conjSubgroup g (minimalRootTorus F)) :=
        (conjSubgroup_inv_conjSubgroup g _).symm
    _ ≤ conjSubgroup g⁻¹ (conjSubgroup g S) := conjSubgroup_mono g⁻¹ hle_conj
    _ = S := conjSubgroup_inv_conjSubgroup g S

/-- Uniqueness of the minimal root torus containing `F`: any root torus `S ≥ F` that is
contained in all root tori containing `F` equals `minimalRootTorus F`. -/
theorem unique_minimalRootTorus {F S : Subgroup (GL (Fin n) K)}
    (hF : IsSimultaneouslyDiagonalizable (F : Set (GL (Fin n) K)))
    (hS : IsRootTorus S) (hFS : F ≤ S)
    (hmin : ∀ S' : Subgroup (GL (Fin n) K), IsRootTorus S' → F ≤ S' → S ≤ S') :
    S = minimalRootTorus F :=
  le_antisymm (hmin (minimalRootTorus F) (isRootTorus_minimalRootTorus hF) (le_minimalRootTorus F))
    (minimalRootTorus_le_of_isRootTorus hS hFS)

/-- Remark 6: any element normalizing `F` also normalizes `minimalRootTorus F`, and for any
subgroup `G` with `[G : G ⊓ F] ≠ 0`, `[G : G ⊓ minimalRootTorus F] ≤ [G : G ⊓ F]`. -/
theorem remark6_normalizer_minimalRootTorus (F G : Subgroup (GL (Fin n) K)) :
    Subgroup.normalizer F ≤ Subgroup.normalizer (minimalRootTorus F : Set (GL (Fin n) K)) ∧
      ((G ⊓ F).relIndex G ≠ 0 →
        (G ⊓ minimalRootTorus F).relIndex G ≤ (G ⊓ F).relIndex G) := by
  refine ⟨fun g hg ↦ ?_, fun hzero ↦
    Subgroup.relIndex_le_of_le_left (inf_le_inf_left G (le_minimalRootTorus F)) hzero⟩
  have hconjF : conjSubgroup g F = F := by
    ext x
    rw [mem_conjSubgroup_iff, Subgroup.mem_normalizer_iff.mp hg]
    have hx : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [hx]
  have hconjS : conjSubgroup g (minimalRootTorus F) = minimalRootTorus F := by
    rw [← minimalRootTorus_conj, hconjF]
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have h1 : g * x * g⁻¹ ∈ conjSubgroup g (minimalRootTorus F) ↔
      g * x * g⁻¹ ∈ minimalRootTorus F := by rw [hconjS]
  rw [mem_conjSubgroup_iff] at h1
  have hx : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  rw [hx] at h1
  exact h1

/-- If `F ≤ G` is an `M`-fan and `G` is finite, then `G ⊓ minimalRootTorus F` is also an `M`-fan
containing `F`. -/
theorem inf_minimalRootTorus_isMFan {M : ℕ} {G F : Subgroup (GL (Fin n) K)} [Finite G]
    (hFG : F ≤ G) (hMF : IsMFan M F) :
    F ≤ G ⊓ minimalRootTorus F ∧ IsMFan M (G ⊓ minimalRootTorus F) := by
  refine ⟨le_inf hFG (le_minimalRootTorus F), ?_⟩
  obtain ⟨hM, g, hdiag, hrat⟩ := hMF
  let F' := conjSubgroup g F
  let S' := minimalRootTorus F'
  have hS'_eq : S' =
      diagonalRootTorus {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ F' → a p.1 = a p.2} :=
    minimalRootTorus_eq_diagonalRootTorus_of_diagonal F' hdiag
  let H := G ⊓ minimalRootTorus F
  let H' := conjSubgroup g H
  have hH'_le_S' : H' ≤ S' := by
    change conjSubgroup g (G ⊓ minimalRootTorus F) ≤ minimalRootTorus F'
    rw [conjSubgroup_inf, ← minimalRootTorus_conj]
    exact inf_le_right
  have hFH' : F' ≤ H' := conjSubgroup_mono g (le_inf hFG (le_minimalRootTorus F))
  have hH_fin : Finite H :=
    Finite.of_injective (Subgroup.inclusion (inf_le_left : H ≤ G)) (Subgroup.inclusion_injective _)
  have hH'_fin : Finite H' :=
    Finite.of_equiv H
      (H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv
  refine ⟨hM, g, ?_, ?_⟩
  · intro h' hh'
    have hh'S : h' ∈ diagonalRootTorus
        {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ F' → a p.1 = a p.2} :=
      hS'_eq ▸ hH'_le_S' hh'
    obtain ⟨a, ha, _⟩ := hh'S
    exact ⟨a, ha⟩
  · intro i j
    by_cases hp : ∀ a : Fin n → Kˣ, glDiagonal a ∈ F' → a i = a j
    · left
      ext r
      simp only [mem_ratioSet_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨1, by simp, by simp [hr]⟩⟩
      rintro ⟨a, haH', rfl⟩
      have haS : glDiagonal a ∈ diagonalRootTorus
          {p : Fin n × Fin n | ∀ a : Fin n → Kˣ, glDiagonal a ∈ F' → a p.1 = a p.2} :=
        hS'_eq ▸ hH'_le_S' haH'
      rw [glDiagonal_mem_diagonalRootTorus_iff] at haS
      rw [haS (i, j) hp, div_self']
    · right
      have hF'_ne : ratioSet F' i j ≠ {1} := by
        intro h1
        apply hp
        intro a ha
        have hmem : a i / a j ∈ ratioSet F' i j := ⟨a, ha, rfl⟩
        rw [h1, Set.mem_singleton_iff, div_eq_one] at hmem
        exact hmem
      have hF'_card : M ≤ (ratioSet F' i j).ncard :=
        (hrat i j).resolve_left hF'_ne
      exact hF'_card.trans (Set.ncard_le_ncard (ratioSet_mono hFH' i j) (ratioSet_finite H' i j))

/-- Every maximal `M`-fan `F` in a finite group `G` has the form `F = G ⊓ minimalRootTorus F`. -/
theorem IsMaximalMFan.eq_inf_minimalRootTorus {M : ℕ} {G F : Subgroup (GL (Fin n) K)} [Finite G]
    (hmax : IsMaximalMFan M G F) :
    F = G ⊓ minimalRootTorus F := by
  obtain ⟨hFG, hMF, hmaxim⟩ := hmax
  obtain ⟨hle, hMinf⟩ := inf_minimalRootTorus_isMFan hFG hMF
  exact hmaxim (G ⊓ minimalRootTorus F) inf_le_left hMinf hle

end MinimalRootTorus

end Papers.arxiv_2305_00722
