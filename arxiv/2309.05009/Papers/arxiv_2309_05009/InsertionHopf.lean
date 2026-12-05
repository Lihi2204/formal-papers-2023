module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.DualHopf
public import Papers.arxiv_2309_05009.InsertionDuality

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel

/-!
# Insertion Product on `HAdj`, Repaired Dual Multiplication, and Algebra Isomorphism

Formalizes the first part of Section 4.2 (`main.tex` lines
3322–3981) of Zhou Mai (`arXiv:2309.05009v1`):
- Connected-component isomorphism extraction for `SymMat.sigmaSum` (`sigmaSumExtractEquiv`,
  `sigmaSumExtractFiber`, `sigmaSumMatrixIsoEquiv`).
- Exact orbit-stabilizer bijection `admPartitionInsertEquiv` between admissible quotient
  factorizations `AdmFactorTriple` and multi-vertex insertion data `InsertFactorTuple`.
- Repaired Proposition 4.2 (`prop_4_2_dual_mul_single`, Eq. (4.4)) and repaired Theorem 4.1
  (`thm_4_1_dual_mul`, `thm_4_1_dual_mul_split`, Eq. (4.5)) weighted by `autCard`.
- Definition 4.1 (`HAdjInsert`, `def_4_1_eq_4_6`, `def_4_1_eq_4_6_sigmaSum`,
  `def_4_1_eq_4_6_single`), well-definedness (`insertMul_wellDefined_of_iso`), Theorem 4.2
  associativity (`thm_4_2_insertMul_assoc`, Eq. (4.7)), and repaired Proposition 4.3
  (`scaledDualEquiv : HAdjInsert ≃ₐ[ℂ] HAdjDual`, `prop_4_3_scaledDualEquiv`, Eq. (4.8)).

## Formalization Notes

1. Proposition 4.2 / Equation (4.4) (`main.tex` lines 3330–3388), Theorem 4.1 / Equation (4.5)
   (`main.tex` lines 3393–3503), and Proposition 4.3 / Equation (4.8) (`main.tex` lines
   3963–3981) omit graph automorphism counts `|Aut(-)|`. Multiple insertions `(i, ι)` can produce
   isomorphic matrices and a matrix `Q` can contain multiple isomorphic submatrices, scaling the
   pairing by `|Aut(Q)| / (|Aut(N)| * |Aut(M)|)`. Repaired via `admPartitionInsertEquiv` and the
   canonical algebra isomorphism `{M} ↦ |Aut(M)| • f_{\{M\}}`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Connected-component isomorphism extraction for `SymMat.sigmaSum` -/

section SigmaExtract

variable {α β : Type*} {U : α → Type*} {W : β → Type*}
  {A_fam : ∀ a : α, SymMat (U a)} {B_fam : ∀ b : β, SymMat (W b)}

private lemma sigmaSum_reachable_iff (hA : ∀ a, (A_fam a).IsConn) (p q : Σ a : α, U a) :
    (SymMat.sigmaSum A_fam).supportGraph.Reachable p q ↔ p.1 = q.1 := by
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      have hxy : x.1 = y.1 := by
        by_contra hne; rw [SymMat.supportGraph_adj] at hadj
        rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩
        rw [SymMat.sigmaSum_mat_ne A_fam hne] at hadj; omega
      exact hxy.trans ih
  · rcases p with ⟨a, u⟩; rcases q with ⟨b, v⟩; intro hab; dsimp only at hab; subst hab
    obtain ⟨w⟩ := ((SymMat.isConn_iff (A_fam a)).mp (hA a)).2.preconnected u v
    induction w with
    | nil => exact .rfl
    | @cons x y _ hadj _ ih =>
      have hadj' : (SymMat.sigmaSum A_fam).supportGraph.Adj ⟨a, x⟩ ⟨a, y⟩ := by
        rw [SymMat.supportGraph_adj, SymMat.sigmaSum_mat_same]
        exact (SymMat.supportGraph_adj (A_fam a) x y).mp hadj
      exact hadj'.reachable.trans ih

omit U W A_fam B_fam in
private lemma matrixIso_reachable_iff {V₁ V₂ : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    (φ : MatrixIso M₁ M₂) (x y : V₁) :
    M₁.supportGraph.Reachable x y ↔ M₂.supportGraph.Reachable (φ.toEquiv x) (φ.toEquiv y) := by
  let hFwd : M₁.supportGraph →g M₂.supportGraph :=
    { toFun := φ.toEquiv
      map_rel' := fun h ↦ by
        rw [SymMat.supportGraph_adj, ← φ.map_mat]; exact (SymMat.supportGraph_adj _ _ _).mp h }
  let hBwd : M₂.supportGraph →g M₁.supportGraph :=
    { toFun := φ.toEquiv.symm
      map_rel' := fun h ↦ by
        rw [SymMat.supportGraph_adj, φ.map_mat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (SymMat.supportGraph_adj _ _ _).mp h }
  constructor
  · rintro ⟨w⟩; exact ⟨w.map hFwd⟩
  · rintro ⟨w⟩; have h := Nonempty.intro (w.map hBwd)
    change M₁.supportGraph.Reachable (φ.toEquiv.symm (φ.toEquiv x))
      (φ.toEquiv.symm (φ.toEquiv y)) at h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

private lemma sigma_fst_eq_mk {ι : Type*} {F : ι → Type*} {p : Σ i : ι, F i} {i : ι}
    (h : p.1 = i) : (⟨i, h ▸ p.2⟩ : Σ c : ι, F c) = p := by
  rcases p with ⟨b, u⟩; dsimp only at h; subst h; rfl

private lemma sigma_cancel {ι₁ ι₂ : Type*} {F₁ : ι₁ → Type*} {F₂ : ι₂ → Type*}
    (f : (Σ i, F₁ i) ≃ (Σ j, F₂ j)) {i : ι₁} {j : ι₂}
    (hf : ∀ x : F₁ i, (f ⟨i, x⟩).1 = j) (hg : ∀ y : F₂ j, (f.symm ⟨j, y⟩).1 = i) (x : F₁ i) :
    (hg (hf x ▸ (f ⟨i, x⟩).2)) ▸ (f.symm ⟨j, hf x ▸ (f ⟨i, x⟩).2⟩).2 = x := by
  have h1 : (⟨i, (hg (hf x ▸ (f ⟨i, x⟩).2)) ▸ (f.symm ⟨j, hf x ▸ (f ⟨i, x⟩).2⟩).2⟩ :
      Σ c, F₁ c) = ⟨i, x⟩ := by
    rw [sigma_fst_eq_mk (hg _), sigma_fst_eq_mk (hf x), f.symm_apply_apply]
  exact eq_of_heq (Sigma.ext_iff.mp h1).2

private lemma matrixIso_map_mat_symm {V₁ V₂ : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    (φ : MatrixIso M₁ M₂) (a b : V₂) :
    M₁.mat (φ.toEquiv.symm a) (φ.toEquiv.symm b) = M₂.mat a b := by
  rw [φ.map_mat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma matrixIso_sigmaSum_map_mat
    (φ : MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam))
    {a : α} {b : β} {u₁ u₂ : U a} {w₁ w₂ : W b}
    (h1 : (⟨b, w₁⟩ : Σ c, W c) = φ.toEquiv ⟨a, u₁⟩)
    (h2 : (⟨b, w₂⟩ : Σ c, W c) = φ.toEquiv ⟨a, u₂⟩) :
    (A_fam a).mat u₁ u₂ = (B_fam b).mat w₁ w₂ := by
  rw [← SymMat.sigmaSum_mat_same A_fam a, φ.map_mat, ← h1, ← h2, SymMat.sigmaSum_mat_same]

/-- Canonical component bijection `α ≃ β` induced by an isomorphism between `SymMat.sigmaSum`
of connected matrix families. -/
noncomputable def sigmaSumExtractEquiv (hA : ∀ a, (A_fam a).IsConn)
    (hB : ∀ b, (B_fam b).IsConn) (φ : MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam)) :
    α ≃ β where
  toFun a := (φ.toEquiv ⟨a, Classical.choice (hA a).nontrivial.to_nonempty⟩).1
  invFun b := (φ.toEquiv.symm ⟨b, Classical.choice (hB b).nontrivial.to_nonempty⟩).1
  left_inv a := by
    let u₀ := Classical.choice (hA a).nontrivial.to_nonempty
    let p := φ.toEquiv ⟨a, u₀⟩
    let w₀ := Classical.choice (hB p.1).nontrivial.to_nonempty
    have hr := (sigmaSum_reachable_iff (A_fam := B_fam) hB ⟨p.1, w₀⟩ p).mpr rfl
    have hr' := (matrixIso_reachable_iff φ (φ.toEquiv.symm ⟨p.1, w₀⟩) ⟨a, u₀⟩).mpr (by
      rw [φ.toEquiv.apply_symm_apply]; exact hr)
    simpa [p, u₀] using (sigmaSum_reachable_iff (A_fam := A_fam) hA _ _).mp hr'
  right_inv b := by
    let w₀ := Classical.choice (hB b).nontrivial.to_nonempty
    let q := φ.toEquiv.symm ⟨b, w₀⟩
    let u₀ := Classical.choice (hA q.1).nontrivial.to_nonempty
    have hr := (sigmaSum_reachable_iff (A_fam := A_fam) hA ⟨q.1, u₀⟩ q).mpr rfl
    simpa [q, w₀] using
      (sigmaSum_reachable_iff (A_fam := B_fam) hB _ _).mp ((matrixIso_reachable_iff φ _ q).mp hr)

lemma sigmaSumExtractEquiv_fst (hA : ∀ a, (A_fam a).IsConn) (hB : ∀ b, (B_fam b).IsConn)
    (φ : MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam)) (a : α) (u : U a) :
    (φ.toEquiv ⟨a, u⟩).1 = sigmaSumExtractEquiv hA hB φ a :=
  (sigmaSum_reachable_iff (A_fam := B_fam) hB _ _).mp <| (matrixIso_reachable_iff φ _ _).mp <|
    (sigmaSum_reachable_iff (A_fam := A_fam) hA ⟨a, u⟩ _).mpr rfl

lemma sigmaSumExtractEquiv_symm_fst (hA : ∀ a, (A_fam a).IsConn) (hB : ∀ b, (B_fam b).IsConn)
    (φ : MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam)) (b : β) (w : W b) :
    (φ.toEquiv.symm ⟨b, w⟩).1 = (sigmaSumExtractEquiv hA hB φ).symm b :=
  (sigmaSum_reachable_iff (A_fam := A_fam) hA _ _).mp <| (matrixIso_reachable_iff φ _ _).mpr <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (sigmaSum_reachable_iff (A_fam := B_fam) hB ⟨b, w⟩ _).mpr rfl

/-- Canonical fiber isomorphism `A_fam a ≃ B_fam (e a)` induced by `φ` between `sigmaSum`s of
connected matrices. -/
noncomputable def sigmaSumExtractFiber (hA : ∀ a, (A_fam a).IsConn)
    (hB : ∀ b, (B_fam b).IsConn) (φ : MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam))
    (a : α) : MatrixIso (A_fam a) (B_fam (sigmaSumExtractEquiv hA hB φ a)) :=
  let e := sigmaSumExtractEquiv hA hB φ
  { toEquiv :=
      { toFun := fun u ↦ (sigmaSumExtractEquiv_fst hA hB φ a u) ▸ (φ.toEquiv ⟨a, u⟩).2
        invFun := fun w ↦
          ((sigmaSumExtractEquiv_symm_fst hA hB φ (e a) w).trans (e.symm_apply_apply a)) ▸
            (φ.toEquiv.symm ⟨e a, w⟩).2
        left_inv := sigma_cancel φ.toEquiv (sigmaSumExtractEquiv_fst hA hB φ a)
          (fun w ↦ (sigmaSumExtractEquiv_symm_fst hA hB φ (e a) w).trans (e.symm_apply_apply a))
        right_inv := sigma_cancel φ.toEquiv.symm
          (fun w ↦ (sigmaSumExtractEquiv_symm_fst hA hB φ (e a) w).trans (e.symm_apply_apply a))
          (sigmaSumExtractEquiv_fst hA hB φ a) }
    map_mat := fun u₁ u₂ ↦
      matrixIso_sigmaSum_map_mat φ
        (sigma_fst_eq_mk (sigmaSumExtractEquiv_fst hA hB φ a u₁))
        (sigma_fst_eq_mk (sigmaSumExtractEquiv_fst hA hB φ a u₂)) }

theorem sigmaSumExtract_apply (hA : ∀ a, (A_fam a).IsConn) (hB : ∀ b, (B_fam b).IsConn)
    (φ : MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam)) (a : α) (u : U a) :
    φ.toEquiv ⟨a, u⟩ =
      ⟨sigmaSumExtractEquiv hA hB φ a, (sigmaSumExtractFiber hA hB φ a).toEquiv u⟩ :=
  (sigma_fst_eq_mk (sigmaSumExtractEquiv_fst hA hB φ a u)).symm

private lemma sigma_cast_mk {ι : Type*} {F : ι → Type*} {i j : ι} (h : i = j) (x : F i) :
    (⟨j, h ▸ x⟩ : Σ k : ι, F k) = ⟨i, x⟩ := by subst h; rfl

private lemma sigma_iso_left_inv (e : α ≃ β) (f : ∀ a, U a ≃ W (e a)) (a : α) (u : U a) :
    (⟨e.symm (e a), (f (e.symm (e a))).symm ((e.apply_symm_apply (e a)).symm ▸ (f a u))⟩ :
      Σ c, U c) = ⟨a, u⟩ := by
  have h1 : e.symm (e a) = a := e.symm_apply_apply a
  have h2 : ((e.apply_symm_apply (e a)).symm ▸ (f a u) : W (e (e.symm (e a)))) =
      f (e.symm (e a)) (h1.symm ▸ u) := by
    have h3 : (⟨e (e.symm (e a)), (e.apply_symm_apply (e a)).symm ▸ (f a u)⟩ : Σ b, W b) =
        ⟨e a, f a u⟩ := sigma_cast_mk (e.apply_symm_apply (e a)).symm (f a u)
    have h4 : (⟨e (e.symm (e a)), f (e.symm (e a)) (h1.symm ▸ u)⟩ : Σ b, W b) =
        ⟨e a, f a u⟩ := by
      generalize e.symm (e a) = a' at h1 ⊢; subst h1; rfl
    exact eq_of_heq (Sigma.ext_iff.mp (h3.trans h4.symm)).2
  rw [h2, (f (e.symm (e a))).symm_apply_apply]; exact sigma_cast_mk h1.symm u

/-- Reassemble a `MatrixIso` between `SymMat.sigmaSum`s from an index bijection and fiber
isomorphisms. -/
def sigmaSumIsoOfFibers (e : α ≃ β) (ψ : ∀ a, MatrixIso (A_fam a) (B_fam (e a))) :
    MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam) where
  toEquiv :=
    { toFun := fun ⟨a, u⟩ ↦ ⟨e a, (ψ a).toEquiv u⟩
      invFun := fun ⟨b, w⟩ ↦
        ⟨e.symm b, (ψ (e.symm b)).toEquiv.symm ((e.apply_symm_apply b).symm ▸ w)⟩
      left_inv := fun ⟨a, u⟩ ↦ sigma_iso_left_inv e (fun c ↦ (ψ c).toEquiv) a u
      right_inv := fun ⟨b, w⟩ ↦ by
        dsimp only; rw [(ψ (e.symm b)).toEquiv.apply_symm_apply]
        exact sigma_cast_mk (e.apply_symm_apply b).symm w }
  map_mat := fun ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ ↦ by
    by_cases h : a₁ = a₂
    · subst h; simp only [Equiv.coe_fn_mk, SymMat.sigmaSum_mat_same]; exact (ψ a₁).map_mat u₁ u₂
    · simp only [Equiv.coe_fn_mk]
      rw [SymMat.sigmaSum_mat_ne A_fam h,
        SymMat.sigmaSum_mat_ne B_fam (fun he ↦ h (e.injective he))]

@[simp]
lemma sigmaSumIsoOfFibers_apply (e : α ≃ β) (ψ : ∀ a, MatrixIso (A_fam a) (B_fam (e a)))
    (a : α) (u : U a) :
    (sigmaSumIsoOfFibers e ψ).toEquiv ⟨a, u⟩ = ⟨e a, (ψ a).toEquiv u⟩ := by rfl

lemma sigmaSumIsoOfFibers_symm_apply (e : α ≃ β) (ψ : ∀ a, MatrixIso (A_fam a) (B_fam (e a)))
    (a : α) (w : W (e a)) :
    (sigmaSumIsoOfFibers e ψ).toEquiv.symm ⟨e a, w⟩ = ⟨a, (ψ a).toEquiv.symm w⟩ :=
  (Equiv.symm_apply_eq _).mpr (by simp)

theorem sigmaSumExtractEquiv_ofFibers (hA : ∀ a, (A_fam a).IsConn)
    (hB : ∀ b, (B_fam b).IsConn) (e : α ≃ β) (ψ : ∀ a, MatrixIso (A_fam a) (B_fam (e a))) :
    sigmaSumExtractEquiv hA hB (sigmaSumIsoOfFibers e ψ) = e := by
  ext a
  have h := sigmaSumExtractEquiv_fst hA hB (sigmaSumIsoOfFibers e ψ) a
    (Classical.choice (hA a).nontrivial.to_nonempty)
  rw [sigmaSumIsoOfFibers_apply] at h; exact h.symm

/-- Canonical equivalence between `MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam)` and
pairs `(e, ψ)` of index bijections and fiber isomorphisms when all summands are connected. -/
noncomputable def sigmaSumMatrixIsoEquiv (hA : ∀ a, (A_fam a).IsConn)
    (hB : ∀ b, (B_fam b).IsConn) :
    MatrixIso (SymMat.sigmaSum A_fam) (SymMat.sigmaSum B_fam) ≃
      (Σ e : α ≃ β, ∀ a : α, MatrixIso (A_fam a) (B_fam (e a))) where
  toFun φ := ⟨sigmaSumExtractEquiv hA hB φ, sigmaSumExtractFiber hA hB φ⟩
  invFun p := sigmaSumIsoOfFibers p.1 p.2
  left_inv φ := MatrixIso.ext <| Equiv.ext fun ⟨a, u⟩ ↦ by
    rw [sigmaSumIsoOfFibers_apply, ← sigmaSumExtract_apply hA hB φ a u]
  right_inv := fun ⟨e, ψ⟩ ↦ by
    have he := sigmaSumExtractEquiv_ofFibers hA hB e ψ
    have hpsi : ∀ {e₁ e₂ : α ≃ β} (h : e₁ = e₂)
        (ψ₁ : ∀ a, MatrixIso (A_fam a) (B_fam (e₁ a)))
        (ψ₂ : ∀ a, MatrixIso (A_fam a) (B_fam (e₂ a))),
        (∀ a u, (⟨e₁ a, (ψ₁ a).toEquiv u⟩ : Σ b : β, W b) = ⟨e₂ a, (ψ₂ a).toEquiv u⟩) →
        (⟨e₁, ψ₁⟩ : Σ e : α ≃ β, ∀ a, MatrixIso (A_fam a) (B_fam (e a))) = ⟨e₂, ψ₂⟩ := by
      intro e₁ e₂ h ψ₁ ψ₂ hu; subst h; congr 1; funext a; ext u
      exact eq_of_heq (Sigma.ext_iff.mp (hu a u)).2
    refine hpsi he _ _ fun a u ↦ ?_
    rw [← sigmaSumExtract_apply hA hB (sigmaSumIsoOfFibers e ψ) a u, sigmaSumIsoOfFibers_apply]

end SigmaExtract

/-! ### Orbit-stabilizer bijection `admPartitionInsertEquiv` -/

/-- Factorizations of `Q` via admissible partial partitions `P` with block components isomorphic
to `SymMat.sigmaSum N_fam` and active-vertex quotient `Q // P` isomorphic to `M`. -/
structure AdmFactorTriple {S_N V_M V_Q : Type*} [Fintype S_N] [Fintype V_M] [Fintype V_Q]
    [DecidableEq V_Q] {W_N : S_N → Type*} (Q : SymMat V_Q) (N_fam : ∀ j, SymMat (W_N j))
    (M : SymMat V_M) where
  /-- Admissible partial partition of `V_Q`. -/
  P : Q.admFinset
  /-- Componentwise isomorphism from contracted blocks of `Q` to `SymMat.sigmaSum N_fam`. -/
  φ_N : MatrixIso (SymMat.sigmaSum fun B : P.1.parts ↦ Q.submat B.1) (SymMat.sigmaSum N_fam)
  /-- Isomorphism from the active-vertex quotient `Q // P` to `M`. -/
  φ_M : MatrixIso (Q.contractAdm P.1) M

noncomputable instance AdmFactorTriple.instFintype {S_N V_M V_Q : Type*} [Fintype S_N]
    [Fintype V_M] [Fintype V_Q] [DecidableEq V_Q] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    (Q : SymMat V_Q) (N_fam : ∀ j, SymMat (W_N j)) (M : SymMat V_M) :
    Fintype (AdmFactorTriple Q N_fam M) :=
  Fintype.ofEquiv
    (Σ P : Q.admFinset,
      MatrixIso (SymMat.sigmaSum fun B : P.1.parts ↦ Q.submat B.1) (SymMat.sigmaSum N_fam) ×
      MatrixIso (Q.contractAdm P.1) M)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, invFun := fun t ↦ ⟨t.P, t.φ_N, t.φ_M⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Multi-vertex insertion decompositions of `Q` by a subset `Λ ⊆ S_N` inserted into `M` and the
complement `Λᶜ` placed in direct sum. -/
structure InsertFactorTuple {S_N V_M V_Q : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [Fintype V_Q] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    (Q : SymMat V_Q) (N_fam : ∀ j, SymMat (W_N j)) (M : SymMat V_M) where
  /-- Subset of components of `N_fam` actively inserted into `M`. -/
  Λ : Finset S_N
  /-- Injective placement of the active components `Λ` into vertices of `M`. -/
  pos : ↥Λ ↪ V_M
  /-- Multi-vertex decomposing map for inserting `(N_fam j)_{j ∈ Λ}` at `pos`. -/
  ι : MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos
  /-- Isomorphism from `Q` to `(N_{Λᶜ}) ⊕ ((N_Λ) ↪_{(pos, ι)} M)`. -/
  φ_Q : MatrixIso Q
    ((SymMat.sigmaSum fun j : {j : S_N // j ∉ Λ} ↦ N_fam j.1).sum
      (M.insertMulti (fun j : ↥Λ ↦ N_fam j.1) pos ι))

noncomputable instance InsertFactorTuple.instFintype {S_N V_M V_Q : Type*} [Fintype S_N]
    [DecidableEq S_N] [Fintype V_M] [Fintype V_Q] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    (Q : SymMat V_Q) (N_fam : ∀ j, SymMat (W_N j)) (M : SymMat V_M) :
    Fintype (InsertFactorTuple Q N_fam M) := by
  classical
  refine Fintype.ofEquiv
    (Σ (Λ : Finset S_N) (pos : ↥Λ ↪ V_M) (ι : MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos),
      MatrixIso Q
        ((SymMat.sigmaSum fun j : {j : S_N // j ∉ Λ} ↦ N_fam j.1).sum
          (M.insertMulti (fun j : ↥Λ ↦ N_fam j.1) pos ι)))
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun t ↦ ⟨t.Λ, t.pos, t.ι, t.φ_Q⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

section AdmBijection

variable {S_N V_M V_Q : Type*} [Fintype S_N] [Fintype V_M] [Fintype V_Q] [DecidableEq V_Q]
  {W_N : S_N → Type*} {Q : SymMat V_Q} {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}

private lemma admFactorTriple_eq_of_eq (t₁ t₂ : AdmFactorTriple Q N_fam M) (hP : t₁.P = t₂.P)
    (hN : ∀ (B : Finset V_Q) (hB₁ : B ∈ t₁.P.1.parts) (hB₂ : B ∈ t₂.P.1.parts) (x : B),
      t₁.φ_N.toEquiv ⟨⟨B, hB₁⟩, x⟩ = t₂.φ_N.toEquiv ⟨⟨B, hB₂⟩, x⟩)
    (hM_inl : ∀ (B : Finset V_Q) (hB₁ : B ∈ t₁.P.1.parts) (hB₂ : B ∈ t₂.P.1.parts)
      (ha₁ : Sum.inl ⟨B, hB₁⟩ ∈ Q.activeVerts t₁.P.1)
      (ha₂ : Sum.inl ⟨B, hB₂⟩ ∈ Q.activeVerts t₂.P.1),
      t₁.φ_M.toEquiv ⟨Sum.inl ⟨B, hB₁⟩, ha₁⟩ = t₂.φ_M.toEquiv ⟨Sum.inl ⟨B, hB₂⟩, ha₂⟩)
    (hM_inr : ∀ (v : V_Q) (hv₁ : v ∉ t₁.P.1.support) (hv₂ : v ∉ t₂.P.1.support)
      (ha₁ : Sum.inr ⟨v, hv₁⟩ ∈ Q.activeVerts t₁.P.1)
      (ha₂ : Sum.inr ⟨v, hv₂⟩ ∈ Q.activeVerts t₂.P.1),
      t₁.φ_M.toEquiv ⟨Sum.inr ⟨v, hv₁⟩, ha₁⟩ = t₂.φ_M.toEquiv ⟨Sum.inr ⟨v, hv₂⟩, ha₂⟩) :
    t₁ = t₂ := by
  rcases t₁ with ⟨P₁, φN₁, φM₁⟩; rcases t₂ with ⟨P₂, φN₂, φM₂⟩
  dsimp only at hP; subst hP; congr 1
  · exact MatrixIso.ext <| Equiv.ext fun ⟨B, x⟩ ↦ hN B.1 B.2 B.2 x
  · exact MatrixIso.ext <| Equiv.ext fun ⟨z, hz⟩ ↦ by
      cases z with
      | inl B => exact hM_inl B.1 B.2 B.2 hz hz
      | inr v => exact hM_inr v.1 v.2 v.2 hz hz

omit [DecidableEq V_Q] in
private lemma insertFactorTuple_eq_of_eq [DecidableEq S_N] [∀ j, Fintype (W_N j)]
    (t₁ t₂ : InsertFactorTuple Q N_fam M) (hΛ : t₁.Λ = t₂.Λ)
    (hpos : ∀ (j : S_N) (hj₁ : j ∈ t₁.Λ) (hj₂ : j ∈ t₂.Λ), t₁.pos ⟨j, hj₁⟩ = t₂.pos ⟨j, hj₂⟩)
    (hιExt : ∀ (j : S_N) (hj₁ : j ∈ t₁.Λ) (hj₂ : j ∈ t₂.Λ)
      (u₁ : {v : V_M // ∀ s : ↥t₁.Λ, v ≠ t₁.pos s})
      (u₂ : {v : V_M // ∀ s : ↥t₂.Λ, v ≠ t₂.pos s}),
      u₁.1 = u₂.1 → ∀ w, t₁.ι.splitExt ⟨j, hj₁⟩ u₁ w = t₂.ι.splitExt ⟨j, hj₂⟩ u₂ w)
    (hιCross : ∀ (j₁ j₂ : S_N) (hj₁ : j₁ ∈ t₁.Λ) (hj₁' : j₁ ∈ t₂.Λ)
      (hj₂ : j₂ ∈ t₁.Λ) (hj₂' : j₂ ∈ t₂.Λ) (w₁ : W_N j₁) (w₂ : W_N j₂),
      t₁.ι.splitCross ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ w₁ w₂ =
        t₂.ι.splitCross ⟨j₁, hj₁'⟩ ⟨j₂, hj₂'⟩ w₁ w₂)
    (hφ_inl : ∀ (j : S_N) (hj₁ : j ∉ t₁.Λ) (hj₂ : j ∉ t₂.Λ) (w : W_N j),
      t₁.φ_Q.toEquiv.symm (Sum.inl ⟨⟨j, hj₁⟩, w⟩) =
        t₂.φ_Q.toEquiv.symm (Sum.inl ⟨⟨j, hj₂⟩, w⟩))
    (hφ_inr_inl : ∀ (j : S_N) (hj₁ : j ∈ t₁.Λ) (hj₂ : j ∈ t₂.Λ) (w : W_N j),
      t₁.φ_Q.toEquiv.symm (Sum.inr (Sum.inl ⟨⟨j, hj₁⟩, w⟩)) =
        t₂.φ_Q.toEquiv.symm (Sum.inr (Sum.inl ⟨⟨j, hj₂⟩, w⟩)))
    (hφ_inr_inr : ∀ (u₁ : {v : V_M // ∀ s : ↥t₁.Λ, v ≠ t₁.pos s})
      (u₂ : {v : V_M // ∀ s : ↥t₂.Λ, v ≠ t₂.pos s}),
      u₁.1 = u₂.1 →
      t₁.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u₁)) =
        t₂.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u₂))) :
    t₁ = t₂ := by
  rcases t₁ with ⟨Λ₁, pos₁, ι₁, φ₁⟩; rcases t₂ with ⟨Λ₂, pos₂, ι₂, φ₂⟩
  dsimp only at hΛ; subst hΛ
  have hposeq : pos₁ = pos₂ := by ext ⟨j, hj⟩; exact hpos j hj hj
  subst hposeq
  have hιeq : ι₁ = ι₂ := by
    ext ⟨j, hj⟩
    · rename_i u w; exact hιExt j hj hj u u rfl w
    · rename_i j₂ w₁ w₂; exact hιCross j j₂.1 hj hj j₂.2 j₂.2 w₁ w₂
  subst hιeq
  have hsym : φ₁.toEquiv.symm = φ₂.toEquiv.symm := Equiv.ext fun y ↦ by
    rcases y with ⟨⟨j, hj⟩, w⟩ | (⟨⟨j, hj⟩, w⟩ | u)
    · exact hφ_inl j hj hj w
    · exact hφ_inr_inl j hj hj w
    · exact hφ_inr_inr u u rfl
  congr 1; apply MatrixIso.ext; ext x
  exact φ₁.toEquiv.symm.injective (by rw [Equiv.symm_apply_apply, hsym, Equiv.symm_apply_apply])

private lemma inr_mem_activeVerts_of_noIsolated (hQ : Q.NoIsolated)
    (P : PartialPartition (Finset.univ : Finset V_Q)) (x : {v : V_Q // v ∉ P.support}) :
    Sum.inr x ∈ Q.activeVerts P := by
  obtain ⟨u, hu⟩ := (SymMat.noIsolated_iff Q).mp hQ x.1
  have hne_xu : u ≠ x.1 := fun h ↦ by subst h; simp at hu
  let w : BlockQuotVert P := blockProj P u
  have hne_xw : Sum.inr x ≠ w := fun h ↦ by
    have hu_mem : u ∈ blockFiber P w := (mem_blockFiber_iff P u w).mpr rfl
    rw [← h, blockFiber_inr, Finset.mem_singleton] at hu_mem; exact hne_xu hu_mem
  refine (SymMat.mem_activeVerts_iff Q P (Sum.inr x)).mpr ⟨w, ?_⟩
  rw [SymMat.contractBlocks_mat_ne Q P hne_xw, blockFiber_inr, Finset.sum_singleton]
  exact Nat.lt_of_lt_of_le hu (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    ((mem_blockFiber_iff P u w).mpr rfl))

private lemma notMem_activeVerts_inl_eq_zero {P : PartialPartition (Finset.univ : Finset V_Q)}
    {B : P.parts} (hB : Sum.inl B ∉ Q.activeVerts P) {u v : V_Q} (hu : u ∈ B.1) (hv : v ∉ B.1) :
    Q.mat u v = 0 := by
  let w : BlockQuotVert P := blockProj P v
  have hne : Sum.inl B ≠ w := fun h ↦ by
    have hv_mem : v ∈ blockFiber P w := (mem_blockFiber_iff P v w).mpr rfl
    rw [← h, blockFiber_inl] at hv_mem; exact hv hv_mem
  have h0 : (Q.contractBlocks P).mat (Sum.inl B) w = 0 := by
    by_contra hpos
    exact hB ((SymMat.mem_activeVerts_iff Q P (Sum.inl B)).mpr ⟨w, Nat.pos_of_ne_zero hpos⟩)
  rw [SymMat.contractBlocks_mat_ne Q P hne, blockFiber_inl] at h0
  have hle : Q.mat u v ≤ ∑ a ∈ B.1, ∑ b ∈ blockFiber P w, Q.mat a b :=
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ((mem_blockFiber_iff P v w).mpr rfl))
      (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ blockFiber P w, Q.mat a b)
        (fun _ _ ↦ Nat.zero_le _) hu)
  omega

private lemma adm_parts_isConn (P : Q.admFinset) (B : P.1.parts) : (Q.submat B.1).IsConn :=
  (SymMat.isAdm_iff Q P.1).mp (SymMat.mem_admFinset_iff.mp P.2) B.1 B.2

private noncomputable def admFwdEquiv (hN : ∀ j, (N_fam j).IsConn)
    (t : AdmFactorTriple Q N_fam M) : t.P.1.parts ≃ S_N :=
  sigmaSumExtractEquiv (adm_parts_isConn t.P) hN t.φ_N

private noncomputable def admFwdBlockIso (hN : ∀ j, (N_fam j).IsConn)
    (t : AdmFactorTriple Q N_fam M) (j : S_N) :
    MatrixIso (Q.submat ((admFwdEquiv hN t).symm j).1) (N_fam j) :=
  let eP := admFwdEquiv hN t
  let hfst : ∀ x : (eP.symm j).1, (t.φ_N.toEquiv ⟨eP.symm j, x⟩).1 = j := fun x ↦
    (sigmaSumExtractEquiv_fst (adm_parts_isConn t.P) hN t.φ_N (eP.symm j) x).trans
      (eP.apply_symm_apply j)
  let hsfst : ∀ w : W_N j, (t.φ_N.toEquiv.symm ⟨j, w⟩).1 = eP.symm j := fun w ↦
    sigmaSumExtractEquiv_symm_fst (adm_parts_isConn t.P) hN t.φ_N j w
  { toEquiv :=
      { toFun := fun x ↦ (hfst x) ▸ (t.φ_N.toEquiv ⟨eP.symm j, x⟩).2
        invFun := fun w ↦ (hsfst w) ▸ (t.φ_N.toEquiv.symm ⟨j, w⟩).2
        left_inv := sigma_cancel t.φ_N.toEquiv hfst hsfst
        right_inv := sigma_cancel t.φ_N.toEquiv.symm hsfst hfst }
    map_mat := fun x₁ x₂ ↦
      matrixIso_sigmaSum_map_mat t.φ_N (sigma_fst_eq_mk (hfst x₁)) (sigma_fst_eq_mk (hfst x₂)) }

private lemma admFwdBlockIso_symm_apply (hN : ∀ j, (N_fam j).IsConn)
    (t : AdmFactorTriple Q N_fam M) (j : S_N) (w : W_N j) :
    (⟨(admFwdEquiv hN t).symm j, (admFwdBlockIso hN t j).toEquiv.symm w⟩ :
      Σ B : t.P.1.parts, B.1) = t.φ_N.toEquiv.symm ⟨j, w⟩ :=
  sigma_fst_eq_mk (sigmaSumExtractEquiv_symm_fst (adm_parts_isConn t.P) hN t.φ_N j w)

private noncomputable def admFwdLambda (hN : ∀ j, (N_fam j).IsConn)
    (t : AdmFactorTriple Q N_fam M) : Finset S_N :=
  Finset.univ.filter fun j : S_N ↦ Sum.inl ((admFwdEquiv hN t).symm j) ∈ Q.activeVerts t.P.1

private lemma mem_admFwdLambda_iff (hN : ∀ j, (N_fam j).IsConn)
    (t : AdmFactorTriple Q N_fam M) (j : S_N) :
    j ∈ admFwdLambda hN t ↔ Sum.inl ((admFwdEquiv hN t).symm j) ∈ Q.activeVerts t.P.1 := by
  simp [admFwdLambda]

private noncomputable def admFwdPos (hN : ∀ j, (N_fam j).IsConn)
    (t : AdmFactorTriple Q N_fam M) : ↥(admFwdLambda hN t) ↪ V_M where
  toFun j :=
    t.φ_M.toEquiv ⟨Sum.inl ((admFwdEquiv hN t).symm j.1), (mem_admFwdLambda_iff hN t j.1).mp j.2⟩
  inj' _ _ h := Subtype.ext <| (admFwdEquiv hN t).symm.injective <|
    Sum.inl.inj (congrArg Subtype.val (t.φ_M.toEquiv.injective h))

private lemma admFwdPos_apply (hN : ∀ j, (N_fam j).IsConn) (t : AdmFactorTriple Q N_fam M)
    (j : ↥(admFwdLambda hN t)) :
    admFwdPos hN t j = t.φ_M.toEquiv
      ⟨Sum.inl ((admFwdEquiv hN t).symm j.1), (mem_admFwdLambda_iff hN t j.1).mp j.2⟩ := rfl

private lemma admFwdUnins_absurd {hN : ∀ j, (N_fam j).IsConn} {t : AdmFactorTriple Q N_fam M}
    (u : {v : V_M // ∀ s : ↥(admFwdLambda hN t), v ≠ admFwdPos hN t s}) {B : t.P.1.parts}
    (hz : (t.φ_M.toEquiv.symm u.1).1 = Sum.inl B) : False := by
  let eP := admFwdEquiv hN t
  have hmem : eP B ∈ admFwdLambda hN t := (mem_admFwdLambda_iff hN t (eP B)).mpr <| by
    rw [eP.symm_apply_apply]; exact hz ▸ (t.φ_M.toEquiv.symm u.1).2
  refine u.2 ⟨eP B, hmem⟩ (t.φ_M.toEquiv.symm.injective ?_)
  rw [admFwdPos_apply, Equiv.symm_apply_apply]
  exact Subtype.ext (hz.trans (congrArg Sum.inl (eP.symm_apply_apply B).symm))

private noncomputable def admFwdUninsEquiv (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) :
    {v : V_Q // v ∉ t.P.1.support} ≃
      {v : V_M // ∀ s : ↥(admFwdLambda hN t), v ≠ admFwdPos hN t s} :=
  let getUnins : {v : V_M // ∀ s, v ≠ admFwdPos hN t s} → {v : V_Q // v ∉ t.P.1.support} :=
    fun u ↦ match hz : (t.φ_M.toEquiv.symm u.1).1 with
      | Sum.inl _ => (admFwdUnins_absurd u hz).elim
      | Sum.inr x => x
  have hspec : ∀ u : {v : V_M // ∀ s, v ≠ admFwdPos hN t s},
      (t.φ_M.toEquiv.symm u.1).1 = Sum.inr (getUnins u) := fun u ↦ by
    dsimp only [getUnins]; split
    · next hz => exact (admFwdUnins_absurd u hz).elim
    · assumption
  { toFun := fun x ↦
      ⟨t.φ_M.toEquiv ⟨Sum.inr x, inr_mem_activeVerts_of_noIsolated hQ t.P.1 x⟩, fun _ hs ↦
        Sum.inr_ne_inl (congrArg Subtype.val (t.φ_M.toEquiv.injective hs))⟩
    invFun := getUnins
    left_inv := fun x ↦ by
      have h := hspec ⟨t.φ_M.toEquiv ⟨Sum.inr x, inr_mem_activeVerts_of_noIsolated hQ t.P.1 x⟩,
        fun _ hs ↦ Sum.inr_ne_inl (congrArg Subtype.val (t.φ_M.toEquiv.injective hs))⟩
      rw [Equiv.symm_apply_apply] at h; exact (Sum.inr.inj h).symm
    right_inv := fun u ↦ Subtype.ext <| by
      have h : (⟨Sum.inr (getUnins u),
          inr_mem_activeVerts_of_noIsolated hQ t.P.1 (getUnins u)⟩ :
          Q.activeVerts t.P.1) = t.φ_M.toEquiv.symm u.1 := Subtype.ext (hspec u).symm
      change t.φ_M.toEquiv ⟨Sum.inr (getUnins u), _⟩ = u.1
      rw [h, Equiv.apply_symm_apply] }

private lemma admFwdUninsEquiv_symm_eq (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M)
    (u : {v : V_M // ∀ s : ↥(admFwdLambda hN t), v ≠ admFwdPos hN t s}) :
    (⟨Sum.inr ((admFwdUninsEquiv hN hQ t).symm u),
      inr_mem_activeVerts_of_noIsolated hQ t.P.1 ((admFwdUninsEquiv hN hQ t).symm u)⟩ :
      Q.activeVerts t.P.1) = t.φ_M.toEquiv.symm u.1 := by
  apply t.φ_M.toEquiv.injective; rw [Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((admFwdUninsEquiv hN hQ t).apply_symm_apply u)

private noncomputable def admFwdMultiDecomp [∀ j, Fintype (W_N j)]
    (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated) (t : AdmFactorTriple Q N_fam M) :
    MultiDecompMap M (fun j : ↥(admFwdLambda hN t) ↦ W_N j.1) (admFwdPos hN t) := by
  classical
  let eP := admFwdEquiv hN t
  let ψ := admFwdBlockIso hN t
  let eqUnins := admFwdUninsEquiv hN hQ t
  exact
    { splitExt := fun j u w ↦ Q.mat ((ψ j.1).toEquiv.symm w).1 (eqUnins.symm u).1
      sum_splitExt := fun j u ↦ by
        have hx := admFwdUninsEquiv_symm_eq hN hQ t u
        have hjAct : Sum.inl (eP.symm j.1) ∈ Q.activeVerts t.P.1 :=
          (mem_admFwdLambda_iff hN t j.1).mp j.2
        calc (∑ w : W_N j.1, Q.mat ((ψ j.1).toEquiv.symm w).1 (eqUnins.symm u).1)
            _ = ∑ b : (eP.symm j.1).1, Q.mat b.1 (eqUnins.symm u).1 :=
              Fintype.sum_equiv (ψ j.1).toEquiv.symm _ _ fun _ ↦ rfl
            _ = ∑ b ∈ (eP.symm j.1).1, Q.mat b (eqUnins.symm u).1 :=
              Finset.sum_coe_sort (eP.symm j.1).1 (fun b ↦ Q.mat b (eqUnins.symm u).1)
            _ = (Q.contractBlocks t.P.1).mat (Sum.inl (eP.symm j.1))
                  (Sum.inr (eqUnins.symm u)) := by
              rw [SymMat.contractBlocks_mat_ne Q t.P.1 Sum.inl_ne_inr, blockFiber_inl,
                blockFiber_inr]; simp only [Finset.sum_singleton]
            _ = (Q.contractAdm t.P.1).mat ⟨Sum.inl (eP.symm j.1), hjAct⟩
                  (t.φ_M.toEquiv.symm u.1) := by rw [← hx, SymMat.contractAdm_mat]
            _ = M.mat (admFwdPos hN t j) u.1 := by
              rw [t.φ_M.map_mat, Equiv.apply_symm_apply]; rfl
      splitCross := fun j₁ j₂ w₁ w₂ ↦
        if j₁ = j₂ then 0 else Q.mat ((ψ j₁.1).toEquiv.symm w₁).1 ((ψ j₂.1).toEquiv.symm w₂).1
      symm_splitCross := fun j₁ j₂ w₁ w₂ ↦ by
        by_cases h : j₁ = j₂
        · subst h; simp
        · simp [h, Ne.symm h, Q.mat_symm]
      sum_splitCross := fun j₁ j₂ ↦ by
        by_cases h : j₁ = j₂
        · subst h; simp
        · have hne : (Sum.inl (eP.symm j₁.1) : BlockQuotVert t.P.1) ≠ Sum.inl (eP.symm j₂.1) :=
            fun e ↦ h (Subtype.ext (eP.symm.injective (Sum.inl.inj e)))
          have h1 : Sum.inl (eP.symm j₁.1) ∈ Q.activeVerts t.P.1 :=
            (mem_admFwdLambda_iff hN t j₁.1).mp j₁.2
          have h2 : Sum.inl (eP.symm j₂.1) ∈ Q.activeVerts t.P.1 :=
            (mem_admFwdLambda_iff hN t j₂.1).mp j₂.2
          calc (∑ w₁ : W_N j₁.1, ∑ w₂ : W_N j₂.1,
                if j₁ = j₂ then 0
                else Q.mat ((ψ j₁.1).toEquiv.symm w₁).1 ((ψ j₂.1).toEquiv.symm w₂).1)
              _ = ∑ w₁ : W_N j₁.1, ∑ w₂ : W_N j₂.1,
                    Q.mat ((ψ j₁.1).toEquiv.symm w₁).1 ((ψ j₂.1).toEquiv.symm w₂).1 := by
                simp only [h, ↓reduceIte]
              _ = ∑ b₁ : (eP.symm j₁.1).1, ∑ b₂ : (eP.symm j₂.1).1, Q.mat b₁.1 b₂.1 :=
                Fintype.sum_equiv (ψ j₁.1).toEquiv.symm _ _ fun _ ↦
                  Fintype.sum_equiv (ψ j₂.1).toEquiv.symm _ _ fun _ ↦ rfl
              _ = ∑ b₁ ∈ (eP.symm j₁.1).1, ∑ b₂ ∈ (eP.symm j₂.1).1, Q.mat b₁ b₂ := by
                rw [← Finset.sum_coe_sort (eP.symm j₁.1).1]
                exact Finset.sum_congr rfl fun b₁ _ ↦
                  Finset.sum_coe_sort (eP.symm j₂.1).1 (Q.mat b₁)
              _ = (Q.contractBlocks t.P.1).mat (Sum.inl (eP.symm j₁.1))
                    (Sum.inl (eP.symm j₂.1)) := by
                rw [SymMat.contractBlocks_mat_ne Q t.P.1 hne, blockFiber_inl, blockFiber_inl]
              _ = M.mat (admFwdPos hN t j₁) (admFwdPos hN t j₂) := by
                rw [← SymMat.contractAdm_mat Q t.P.1 ⟨_, h1⟩ ⟨_, h2⟩, t.φ_M.map_mat]; rfl }

private noncomputable def admFwdVertInv (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) :
    (Σ j : {j : S_N // j ∉ admFwdLambda hN t}, W_N j.1) ⊕
      MultiInsertVert V_M (fun j : ↥(admFwdLambda hN t) ↦ W_N j.1) (admFwdPos hN t) → V_Q
  | Sum.inl ⟨j, w⟩ => ((admFwdBlockIso hN t j.1).toEquiv.symm w).1
  | Sum.inr (Sum.inl ⟨j, w⟩) => ((admFwdBlockIso hN t j.1).toEquiv.symm w).1
  | Sum.inr (Sum.inr u) => ((admFwdUninsEquiv hN hQ t).symm u).1

private lemma admFwd_block_disjoint {hN : ∀ j, (N_fam j).IsConn}
    {t : AdmFactorTriple Q N_fam M} {j₁ j₂ : S_N} (hne : j₁ ≠ j₂)
    (w₁ : W_N j₁) (w₂ : W_N j₂) :
    ((admFwdBlockIso hN t j₁).toEquiv.symm w₁).1 ≠
      ((admFwdBlockIso hN t j₂).toEquiv.symm w₂).1 := fun h ↦ by
  let eP := admFwdEquiv hN t
  have hdisj := t.P.1.pairwiseDisjoint (eP.symm j₁).2 (eP.symm j₂).2
    (fun e ↦ hne (eP.symm.injective (Subtype.ext e)))
  exact Finset.disjoint_left.mp hdisj ((admFwdBlockIso hN t j₁).toEquiv.symm w₁).2
    (h ▸ ((admFwdBlockIso hN t j₂).toEquiv.symm w₂).2)

private lemma admFwd_block_ne_unins {hN : ∀ j, (N_fam j).IsConn} {hQ : Q.NoIsolated}
    {t : AdmFactorTriple Q N_fam M} (j : S_N) (w : W_N j)
    (u : {v : V_M // ∀ s : ↥(admFwdLambda hN t), v ≠ admFwdPos hN t s}) :
    ((admFwdBlockIso hN t j).toEquiv.symm w).1 ≠ ((admFwdUninsEquiv hN hQ t).symm u).1 := fun h ↦
  ((admFwdUninsEquiv hN hQ t).symm u).2 (t.P.1.mem_support_iff.mpr
    ⟨_, ((admFwdEquiv hN t).symm j).2, h ▸ ((admFwdBlockIso hN t j).toEquiv.symm w).2⟩)

private lemma admFwd_block_eq_same {hN : ∀ j, (N_fam j).IsConn}
    {t : AdmFactorTriple Q N_fam M} {j : S_N} {w₁ w₂ : W_N j}
    (h : ((admFwdBlockIso hN t j).toEquiv.symm w₁).1 =
      ((admFwdBlockIso hN t j).toEquiv.symm w₂).1) : w₁ = w₂ :=
  (admFwdBlockIso hN t j).toEquiv.symm.injective (Subtype.ext h)

private lemma admFwdVertInv_bijective (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) : Function.Bijective (admFwdVertInv hN hQ t) := by
  let eP := admFwdEquiv hN t
  let ψ := admFwdBlockIso hN t
  let eqUnins := admFwdUninsEquiv hN hQ t
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro (⟨⟨j₁, hj₁⟩, w₁⟩ | (⟨⟨j₁, hj₁⟩, w₁⟩ | u₁))
      (⟨⟨j₂, hj₂⟩, w₂⟩ | (⟨⟨j₂, hj₂⟩, w₂⟩ | u₂)) h <;> dsimp only [admFwdVertInv] at h
    · by_cases hjj : j₁ = j₂
      · subst hjj; rw [admFwd_block_eq_same h]
      · exact (admFwd_block_disjoint hjj w₁ w₂ h).elim
    · exact (admFwd_block_disjoint (fun e ↦ by subst e; exact hj₁ hj₂) w₁ w₂ h).elim
    · exact (admFwd_block_ne_unins j₁ w₁ u₂ h).elim
    · exact (admFwd_block_disjoint (fun e ↦ by subst e; exact hj₂ hj₁) w₁ w₂ h).elim
    · by_cases hjj : j₁ = j₂
      · subst hjj; rw [admFwd_block_eq_same h]
      · exact (admFwd_block_disjoint hjj w₁ w₂ h).elim
    · exact (admFwd_block_ne_unins j₁ w₁ u₂ h).elim
    · exact (admFwd_block_ne_unins j₂ w₂ u₁ h.symm).elim
    · exact (admFwd_block_ne_unins j₂ w₂ u₁ h.symm).elim
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (eqUnins.symm.injective (Subtype.ext h))
  · by_cases hv : v ∈ t.P.1.support
    · obtain ⟨B, hBP, hvB⟩ := t.P.1.mem_support_iff.mp hv
      let j := eP ⟨B, hBP⟩
      have hjB : (eP.symm j).1 = B := congrArg Subtype.val (eP.symm_apply_apply ⟨B, hBP⟩)
      let v' : (eP.symm j).1 := ⟨v, hjB ▸ hvB⟩
      let w : W_N j := (ψ j).toEquiv v'
      have hval : ((ψ j).toEquiv.symm w).1 = v := by
        dsimp only [w]; exact congrArg Subtype.val ((ψ j).toEquiv.symm_apply_apply v')
      by_cases hj : j ∈ admFwdLambda hN t
      · exact ⟨Sum.inr (Sum.inl ⟨⟨j, hj⟩, w⟩), hval⟩
      · exact ⟨Sum.inl ⟨⟨j, hj⟩, w⟩, hval⟩
    · refine ⟨Sum.inr (Sum.inr (eqUnins ⟨v, hv⟩)), ?_⟩
      change (eqUnins.symm (eqUnins ⟨v, hv⟩)).1 = v; rw [Equiv.symm_apply_apply]

private noncomputable def admFwdVertEquiv (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) :
    (Σ j : {j : S_N // j ∉ admFwdLambda hN t}, W_N j.1) ⊕
      MultiInsertVert V_M (fun j : ↥(admFwdLambda hN t) ↦ W_N j.1) (admFwdPos hN t) ≃ V_Q :=
  Equiv.ofBijective (admFwdVertInv hN hQ t) (admFwdVertInv_bijective hN hQ t)

private lemma admFwdVertEquiv_map_mat [∀ j, Fintype (W_N j)]
    (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated) (t : AdmFactorTriple Q N_fam M)
    (y₁ y₂ : (Σ j : {j : S_N // j ∉ admFwdLambda hN t}, W_N j.1) ⊕
      MultiInsertVert V_M (fun j : ↥(admFwdLambda hN t) ↦ W_N j.1) (admFwdPos hN t)) :
    ((SymMat.sigmaSum fun j : {j : S_N // j ∉ admFwdLambda hN t} ↦ N_fam j.1).sum
      (M.insertMulti (fun j : ↥(admFwdLambda hN t) ↦ N_fam j.1)
        (admFwdPos hN t) (admFwdMultiDecomp hN hQ t))).mat y₁ y₂ =
      Q.mat (admFwdVertEquiv hN hQ t y₁) (admFwdVertEquiv hN hQ t y₂) := by
  classical
  let eP := admFwdEquiv hN t
  let ψ := admFwdBlockIso hN t
  let eqUnins := admFwdUninsEquiv hN hQ t
  change _ = Q.mat (admFwdVertInv hN hQ t y₁) (admFwdVertInv hN hQ t y₂)
  have hnotAct : ∀ j : S_N, j ∉ admFwdLambda hN t → Sum.inl (eP.symm j) ∉ Q.activeVerts t.P.1 :=
    fun j hj hm ↦ hj ((mem_admFwdLambda_iff hN t j).mpr hm)
  have hnotMemB : ∀ (j₁ j₂ : S_N), j₁ ≠ j₂ → ∀ (w₂ : W_N j₂),
      ((ψ j₂).toEquiv.symm w₂).1 ∉ (eP.symm j₁).1 := fun j₁ j₂ hne w₂ hm ↦
    Finset.disjoint_left.mp (t.P.1.pairwiseDisjoint (eP.symm j₁).2 (eP.symm j₂).2
      (fun e ↦ hne (eP.symm.injective (Subtype.ext e)))) hm ((ψ j₂).toEquiv.symm w₂).2
  have hnotMemUnins : ∀ (j₁ : S_N)
      (u : {v : V_M // ∀ s : ↥(admFwdLambda hN t), v ≠ admFwdPos hN t s}),
      (eqUnins.symm u).1 ∉ (eP.symm j₁).1 := fun j₁ u hm ↦
    (eqUnins.symm u).2 (t.P.1.mem_support_iff.mpr ⟨_, (eP.symm j₁).2, hm⟩)
  rcases y₁ with ⟨⟨j₁, hj₁⟩, w₁⟩ | (⟨⟨j₁, hj₁⟩, w₁⟩ | u₁) <;>
    rcases y₂ with ⟨⟨j₂, hj₂⟩, w₂⟩ | (⟨⟨j₂, hj₂⟩, w₂⟩ | u₂)
  · by_cases hjj : j₁ = j₂
    · subst hjj; rw [SymMat.sum_mat_inl_inl, SymMat.sigmaSum_mat_same]
      exact (matrixIso_map_mat_symm (ψ j₁) w₁ w₂).symm
    · have hsub : (⟨j₁, hj₁⟩ : {j : S_N // j ∉ admFwdLambda hN t}) ≠ ⟨j₂, hj₂⟩ :=
        fun e ↦ hjj (congrArg Subtype.val e)
      rw [SymMat.sum_mat_inl_inl, SymMat.sigmaSum_mat_ne _ hsub]
      exact (notMem_activeVerts_inl_eq_zero (hnotAct j₁ hj₁)
        ((ψ j₁).toEquiv.symm w₁).2 (hnotMemB j₁ j₂ hjj w₂)).symm
  · rw [SymMat.sum_mat_inl_inr]
    exact (notMem_activeVerts_inl_eq_zero (hnotAct j₁ hj₁)
      ((ψ j₁).toEquiv.symm w₁).2 (hnotMemB j₁ j₂ (fun e ↦ by subst e; exact hj₁ hj₂) w₂)).symm
  · rw [SymMat.sum_mat_inl_inr]
    exact (notMem_activeVerts_inl_eq_zero (hnotAct j₁ hj₁)
      ((ψ j₁).toEquiv.symm w₁).2 (hnotMemUnins j₁ u₂)).symm
  · rw [SymMat.sum_mat_inr_inl, Q.mat_symm]
    exact (notMem_activeVerts_inl_eq_zero (hnotAct j₂ hj₂)
      ((ψ j₂).toEquiv.symm w₂).2 (hnotMemB j₂ j₁ (fun e ↦ by subst e; exact hj₂ hj₁) w₁)).symm
  · by_cases hjj : j₁ = j₂
    · subst hjj; rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inl_same]
      exact (matrixIso_map_mat_symm (ψ j₁) w₁ w₂).symm
    · have hsub : (⟨j₁, hj₁⟩ : ↥(admFwdLambda hN t)) ≠ ⟨j₂, hj₂⟩ :=
        fun e ↦ hjj (congrArg Subtype.val e)
      rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inl_ne _ _ _ _ hsub]
      change (if (⟨j₁, hj₁⟩ : ↥(admFwdLambda hN t)) = ⟨j₂, hj₂⟩ then 0 else
        Q.mat ((ψ j₁).toEquiv.symm w₁).1 ((ψ j₂).toEquiv.symm w₂).1) = _
      simp only [hsub, ↓reduceIte]; rfl
  · rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inl_inr]; rfl
  · rw [SymMat.sum_mat_inr_inl, Q.mat_symm]
    exact (notMem_activeVerts_inl_eq_zero (hnotAct j₂ hj₂)
      ((ψ j₂).toEquiv.symm w₂).2 (hnotMemUnins j₂ u₁)).symm
  · rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inr_inl, Q.mat_symm]; rfl
  · rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inr_inr]
    have hx₁ := admFwdUninsEquiv_symm_eq hN hQ t u₁
    have hx₂ := admFwdUninsEquiv_symm_eq hN hQ t u₂
    calc M.mat u₁.1 u₂.1
        _ = (Q.contractAdm t.P.1).mat (t.φ_M.toEquiv.symm u₁.1) (t.φ_M.toEquiv.symm u₂.1) :=
          (matrixIso_map_mat_symm t.φ_M u₁.1 u₂.1).symm
        _ = (Q.contractBlocks t.P.1).mat (Sum.inr (eqUnins.symm u₁))
              (Sum.inr (eqUnins.symm u₂)) := by
          rw [← hx₁, ← hx₂, SymMat.contractAdm_mat]
        _ = Q.mat (eqUnins.symm u₁).1 (eqUnins.symm u₂).1 :=
          SymMat.contractBlocks_mat_inr_inr Q t.P.1 _ _

variable [DecidableEq S_N] [∀ j, Fintype (W_N j)]

private noncomputable def admFwd (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) : InsertFactorTuple Q N_fam M where
  Λ := admFwdLambda hN t
  pos := admFwdPos hN t
  ι := admFwdMultiDecomp hN hQ t
  φ_Q :=
    { toEquiv := (admFwdVertEquiv hN hQ t).symm
      map_mat := fun v₁ v₂ ↦ by
        let eV := admFwdVertEquiv hN hQ t
        have h := (admFwdVertEquiv_map_mat hN hQ t (eV.symm v₁) (eV.symm v₂)).symm
        rwa [eV.apply_symm_apply, eV.apply_symm_apply] at h }

private lemma admFwd_splitCross_ne (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) {j₁ j₂ : ↥(admFwdLambda hN t)} (hne : j₁ ≠ j₂)
    (w₁ : W_N j₁.1) (w₂ : W_N j₂.1) :
    (admFwd hN hQ t).ι.splitCross j₁ j₂ w₁ w₂ =
      Q.mat ((admFwdBlockIso hN t j₁.1).toEquiv.symm w₁).1
        ((admFwdBlockIso hN t j₂.1).toEquiv.symm w₂).1 := by
  dsimp only [admFwd, admFwdMultiDecomp]
  simp only [hne, ↓reduceIte]

private lemma admFwd_φ_Q_symm_inl (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) (j : {j : S_N // j ∉ (admFwd hN hQ t).Λ}) (w : W_N j.1) :
    (admFwd hN hQ t).φ_Q.toEquiv.symm (Sum.inl ⟨j, w⟩) =
      ((admFwdBlockIso hN t j.1).toEquiv.symm w).1 := rfl

private lemma admFwd_φ_Q_symm_inr_inl (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) (j : ↥(admFwd hN hQ t).Λ) (w : W_N j.1) :
    (admFwd hN hQ t).φ_Q.toEquiv.symm (Sum.inr (Sum.inl ⟨j, w⟩)) =
      ((admFwdBlockIso hN t j.1).toEquiv.symm w).1 := rfl

private lemma admFwd_φ_Q_symm_inr_inr (hN : ∀ j, (N_fam j).IsConn) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M)
    (u : {v : V_M // ∀ s : ↥(admFwd hN hQ t).Λ, v ≠ (admFwd hN hQ t).pos s}) :
    (admFwd hN hQ t).φ_Q.toEquiv.symm (Sum.inr (Sum.inr u)) =
      ((admFwdUninsEquiv hN hQ t).symm u).1 := rfl

private abbrev bwdVert (t : InsertFactorTuple Q N_fam M) (j : S_N) (w : W_N j) :
    (Σ k : {k : S_N // k ∉ t.Λ}, W_N k.1) ⊕
      MultiInsertVert V_M (fun k : ↥t.Λ ↦ W_N k.1) t.pos :=
  if hj : j ∈ t.Λ then Sum.inr (Sum.inl ⟨⟨j, hj⟩, w⟩) else Sum.inl ⟨⟨j, hj⟩, w⟩

omit [DecidableEq V_Q] in
private lemma bwdVert_inj_iff {t : InsertFactorTuple Q N_fam M} {j₁ j₂ : S_N}
    {w₁ : W_N j₁} {w₂ : W_N j₂} (h : bwdVert t j₁ w₁ = bwdVert t j₂ w₂) :
    ∃ e : j₁ = j₂, e ▸ w₁ = w₂ := by
  by_cases hj₁ : j₁ ∈ t.Λ <;> by_cases hj₂ : j₂ ∈ t.Λ <;>
    simp only [bwdVert, hj₁, hj₂, ↓reduceDIte] at h
  · have hsig := Sum.inl.inj (Sum.inr.inj h)
    have hj : j₁ = j₂ := congrArg Subtype.val (Sigma.ext_iff.mp hsig).1
    subst hj; exact ⟨rfl, eq_of_heq (Sigma.ext_iff.mp hsig).2⟩
  · exact (Sum.inr_ne_inl h).elim
  · exact (Sum.inl_ne_inr h).elim
  · have hsig := Sum.inl.inj h
    have hj : j₁ = j₂ := congrArg Subtype.val (Sigma.ext_iff.mp hsig).1
    subst hj; exact ⟨rfl, eq_of_heq (Sigma.ext_iff.mp hsig).2⟩

omit [DecidableEq V_Q] in
private lemma bwdVert_left_inj (t : InsertFactorTuple Q N_fam M) (j : S_N) {w₁ w₂ : W_N j}
    (h : bwdVert t j w₁ = bwdVert t j w₂) : w₁ = w₂ := by
  by_cases hj : j ∈ t.Λ <;> simp only [bwdVert, hj, ↓reduceDIte] at h
  · exact eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).2
  · exact eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj h)).2

private noncomputable def admBwdBlockQ (t : InsertFactorTuple Q N_fam M) (j : S_N) : Finset V_Q :=
  (Finset.univ : Finset (W_N j)).map
    ⟨fun w ↦ t.φ_Q.toEquiv.symm (bwdVert t j w), fun _ _ h ↦
      bwdVert_left_inj t j (t.φ_Q.toEquiv.symm.injective h)⟩

omit [DecidableEq V_Q] in
private lemma mem_admBwdBlockQ_iff (t : InsertFactorTuple Q N_fam M) (j : S_N) (v : V_Q) :
    v ∈ admBwdBlockQ t j ↔ ∃ w : W_N j, t.φ_Q.toEquiv v = bwdVert t j w := by
  simp only [admBwdBlockQ, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun w ↦ by
    change t.φ_Q.toEquiv.symm (bwdVert t j w) = v ↔ t.φ_Q.toEquiv v = bwdVert t j w
    rw [t.φ_Q.toEquiv.symm_apply_eq, eq_comm]

omit [DecidableEq V_Q] in
private lemma admBwdBlockQ_nonempty (hN : ∀ j, (N_fam j).IsConn)
    (t : InsertFactorTuple Q N_fam M) (j : S_N) : (admBwdBlockQ t j).Nonempty := by
  obtain ⟨w⟩ := (hN j).nontrivial.to_nonempty
  exact ⟨_, Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩

omit [DecidableEq V_Q] in
private lemma admBwdBlockQ_disjoint (t : InsertFactorTuple Q N_fam M) {j₁ j₂ : S_N}
    (hne : j₁ ≠ j₂) : Disjoint (admBwdBlockQ t j₁) (admBwdBlockQ t j₂) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂
  obtain ⟨w₁, h₁⟩ := (mem_admBwdBlockQ_iff t j₁ v).mp hv₁
  obtain ⟨w₂, h₂⟩ := (mem_admBwdBlockQ_iff t j₂ v).mp hv₂
  exact hne (bwdVert_inj_iff (h₁.symm.trans h₂)).1

omit [DecidableEq V_Q] in
private lemma admBwdBlockQ_injective (hN : ∀ j, (N_fam j).IsConn)
    (t : InsertFactorTuple Q N_fam M) : Function.Injective (admBwdBlockQ t) := fun j₁ j₂ h ↦ by
  by_contra hne
  obtain ⟨v, hv⟩ := admBwdBlockQ_nonempty hN t j₁
  exact Finset.disjoint_left.mp (admBwdBlockQ_disjoint t hne) hv (h ▸ hv)

private noncomputable def admBwdBlockIso (t : InsertFactorTuple Q N_fam M) (j : S_N) :
    MatrixIso (N_fam j) (Q.submat (admBwdBlockQ t j)) := by
  classical
  let g : W_N j → admBwdBlockQ t j := fun w ↦
    ⟨t.φ_Q.toEquiv.symm (bwdVert t j w), Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun _ _ h ↦ bwdVert_left_inj t j (t.φ_Q.toEquiv.symm.injective
      (congrArg Subtype.val h)), fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := (mem_admBwdBlockQ_iff t j v).mp hv
    exact ⟨w, Subtype.ext (t.φ_Q.toEquiv.symm_apply_eq.mpr hw.symm)⟩
  refine { toEquiv := Equiv.ofBijective g hg_bij, map_mat := fun w₁ w₂ ↦ ?_ }
  change (N_fam j).mat w₁ w₂ = Q.mat (g w₁).1 (g w₂).1
  dsimp only [g]; rw [matrixIso_map_mat_symm t.φ_Q]
  by_cases hj : j ∈ t.Λ <;> simp only [bwdVert, hj, ↓reduceDIte]
  · rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inl_same]
  · rw [SymMat.sum_mat_inl_inl, SymMat.sigmaSum_mat_same]

omit [DecidableEq V_Q] in
private lemma admBwdBlockIso_apply (t : InsertFactorTuple Q N_fam M) (j : S_N) (w : W_N j) :
    ((admBwdBlockIso t j).toEquiv w).1 = t.φ_Q.toEquiv.symm (bwdVert t j w) := rfl

private noncomputable def admBwdPart (hN : ∀ j, (N_fam j).IsConn)
    (t : InsertFactorTuple Q N_fam M) : Q.admFinset :=
  let P : PartialPartition (Finset.univ : Finset V_Q) :=
    { parts := Finset.univ.image (admBwdBlockQ t)
      subset_base := fun _ _ ↦ Finset.subset_univ _
      nonempty_of_mem := fun _ hB ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB; exact admBwdBlockQ_nonempty hN t j
      pairwiseDisjoint := fun B₁ hB₁ B₂ hB₂ hne ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hB₂
        exact admBwdBlockQ_disjoint t fun h ↦ hne (congrArg (admBwdBlockQ t) h) }
  ⟨P, SymMat.mem_admFinset_iff.mpr ((SymMat.isAdm_iff Q P).mpr fun B hB ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact (admBwdBlockIso t j).isConn_iff.mp (hN j))⟩

private noncomputable def admBwdPartsEquiv (hN : ∀ j, (N_fam j).IsConn)
    (t : InsertFactorTuple Q N_fam M) : S_N ≃ (admBwdPart hN t).1.parts where
  toFun j := ⟨admBwdBlockQ t j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  invFun B := (Finset.mem_image.mp B.2).choose
  left_inv j := admBwdBlockQ_injective hN t
    (Finset.mem_image.mp
      (Finset.mem_image_of_mem (admBwdBlockQ t) (Finset.mem_univ j))).choose_spec.2
  right_inv B := Subtype.ext (Finset.mem_image.mp B.2).choose_spec.2

private lemma admBwd_mem_support_iff (hN : ∀ j, (N_fam j).IsConn)
    (t : InsertFactorTuple Q N_fam M) (v : V_Q) :
    v ∈ (admBwdPart hN t).1.support ↔
      ¬ ∃ u : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s}, t.φ_Q.toEquiv v = Sum.inr (Sum.inr u) := by
  rw [(admBwdPart hN t).1.mem_support_iff]; constructor
  · rintro ⟨B, hBP, hvB⟩ ⟨u, hu⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hBP
    obtain ⟨w, hw⟩ := (mem_admBwdBlockQ_iff t j v).mp hvB
    rw [hu] at hw
    by_cases hj : j ∈ t.Λ <;> simp only [bwdVert, hj, ↓reduceDIte] at hw
    · exact Sum.inr_ne_inl (Sum.inr.inj hw)
    · exact Sum.inr_ne_inl hw
  · intro hnot; cases hq : t.φ_Q.toEquiv v with
    | inl p =>
      refine ⟨admBwdBlockQ t p.1.1, Finset.mem_image_of_mem _ (Finset.mem_univ p.1.1),
        (mem_admBwdBlockQ_iff t p.1.1 v).mpr ⟨p.2, ?_⟩⟩
      simp only [bwdVert, p.1.2, ↓reduceDIte]; exact hq
    | inr z => cases z with
      | inl p =>
        refine ⟨admBwdBlockQ t p.1.1, Finset.mem_image_of_mem _ (Finset.mem_univ p.1.1),
          (mem_admBwdBlockQ_iff t p.1.1 v).mpr ⟨p.2, ?_⟩⟩
        simp only [bwdVert, p.1.2, ↓reduceDIte]; exact hq
      | inr u => exact (hnot ⟨u, hq⟩).elim

private lemma admBwd_inl_active_iff (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (t : InsertFactorTuple Q N_fam M) (j : S_N) :
    Sum.inl (admBwdPartsEquiv hN t j) ∈ Q.activeVerts (admBwdPart hN t).1 ↔ j ∈ t.Λ := by
  classical
  let P := (admBwdPart hN t).1
  let eParts := admBwdPartsEquiv hN t
  constructor
  · intro ha; by_contra hj
    obtain ⟨w_op, hw_op⟩ := (SymMat.mem_activeVerts_iff Q P (Sum.inl (eParts j))).mp ha
    have hne_z : Sum.inl (eParts j) ≠ w_op := fun h ↦ by subst h; simp at hw_op
    rw [SymMat.contractBlocks_mat_ne Q P hne_z, blockFiber_inl] at hw_op
    obtain ⟨a, haB, hb_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hw_op)
    obtain ⟨b, hbB, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_sum
    have hb_not : b ∉ admBwdBlockQ t j := fun hm ↦
      Finset.disjoint_left.mp (blockFiber_disjoint P hne_z)
        (by rw [blockFiber_inl]; exact hm) hbB
    obtain ⟨w₁, hw₁⟩ := (mem_admBwdBlockQ_iff t j a).mp haB
    simp only [bwdVert, hj, ↓reduceDIte] at hw₁
    have hmat := t.φ_Q.map_mat a b; rw [hw₁] at hmat
    cases hb_eq : t.φ_Q.toEquiv b with
    | inl p =>
      rw [hb_eq, SymMat.sum_mat_inl_inl] at hmat
      by_cases hpj : p.1.1 = j
      · exact hb_not ((mem_admBwdBlockQ_iff t j b).mpr ⟨hpj ▸ p.2, by
          simp only [bwdVert, hj, ↓reduceDIte]; rw [hb_eq]; subst hpj; rfl⟩)
      · have hpne : (⟨j, hj⟩ : {k : S_N // k ∉ t.Λ}) ≠ p.1 :=
          fun e ↦ hpj (congrArg Subtype.val e).symm
        rw [SymMat.sigmaSum_mat_ne _ hpne] at hmat; exact hab hmat
    | inr _ => rw [hb_eq, SymMat.sum_mat_inl_inr] at hmat; exact hab hmat
  · intro hj
    obtain ⟨v', hv'⟩ := (SymMat.noIsolated_iff M).mp hM (t.pos ⟨j, hj⟩)
    by_cases hex : ∃ s : ↥t.Λ, v' = t.pos s
    · obtain ⟨s, rfl⟩ := hex
      have hsj : s.1 ≠ j := fun h ↦ by
        have hs' : s = ⟨j, hj⟩ := Subtype.ext h; rw [hs', M.diag_zero] at hv'; simp at hv'
      have hsum : 0 < ∑ w₁ : W_N j, ∑ w₂ : W_N s.1, t.ι.splitCross ⟨j, hj⟩ s w₁ w₂ := by
        rw [t.ι.sum_splitCross ⟨j, hj⟩ s]; exact hv'
      obtain ⟨w₁, _, hw₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum)
      obtain ⟨w₂, _, hw₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw₁
      let a := t.φ_Q.toEquiv.symm (bwdVert t j w₁)
      let b := t.φ_Q.toEquiv.symm (bwdVert t s.1 w₂)
      have ha : a ∈ admBwdBlockQ t j := (mem_admBwdBlockQ_iff t j a).mpr ⟨w₁, by simp [a]⟩
      have hb : b ∈ admBwdBlockQ t s.1 := (mem_admBwdBlockQ_iff t s.1 b).mpr ⟨w₂, by simp [b]⟩
      have hne_B : (Sum.inl (eParts j) : BlockQuotVert P) ≠ Sum.inl (eParts s.1) := fun e ↦
        hsj (eParts.injective (Sum.inl.inj e)).symm
      refine (SymMat.mem_activeVerts_iff Q P (Sum.inl (eParts j))).mpr ⟨Sum.inl (eParts s.1), ?_⟩
      rw [SymMat.contractBlocks_mat_ne Q P hne_B, blockFiber_inl, blockFiber_inl]
      have hQab : 0 < Q.mat a b := by
        dsimp only [a, b]; rw [matrixIso_map_mat_symm t.φ_Q]
        simp only [bwdVert, hj, s.2, ↓reduceDIte, SymMat.sum_mat_inr_inr]
        rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ (s₁ := ⟨j, hj⟩) (s₂ := s)
          (fun e ↦ hsj (congrArg Subtype.val e).symm)]
        exact Nat.pos_of_ne_zero hw₂
      exact lt_of_lt_of_le hQab (le_trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb)
        (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ admBwdBlockQ t s.1, Q.mat x y)
          (fun _ _ ↦ Nat.zero_le _) ha))
    · let u : {v : V_M // ∀ s : ↥t.Λ, v ≠ t.pos s} := ⟨v', fun s hs ↦ hex ⟨s, hs⟩⟩
      have hsum : 0 < ∑ w₁ : W_N j, t.ι.splitExt ⟨j, hj⟩ u w₁ := by
        rw [t.ι.sum_splitExt ⟨j, hj⟩ u]; exact hv'
      obtain ⟨w₁, _, hw₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum)
      let a := t.φ_Q.toEquiv.symm (bwdVert t j w₁)
      let b := t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))
      have ha : a ∈ admBwdBlockQ t j := (mem_admBwdBlockQ_iff t j a).mpr ⟨w₁, by simp [a]⟩
      have hb : b ∉ P.support := fun hm ↦
        (admBwd_mem_support_iff hN t b).mp hm ⟨u, by simp [b]⟩
      refine (SymMat.mem_activeVerts_iff Q P (Sum.inl (eParts j))).mpr ⟨Sum.inr ⟨b, hb⟩, ?_⟩
      rw [SymMat.contractBlocks_mat_ne Q P Sum.inl_ne_inr, blockFiber_inl, blockFiber_inr]
      change 0 < ∑ x ∈ admBwdBlockQ t j, ∑ y ∈ ({b} : Finset V_Q), Q.mat x y
      simp only [Finset.sum_singleton]
      have hQab : 0 < Q.mat a b := by
        dsimp only [a, b]; rw [matrixIso_map_mat_symm t.φ_Q]
        simp only [bwdVert, hj, ↓reduceDIte, SymMat.sum_mat_inr_inr,
          SymMat.insertMulti_mat_inl_inr]
        exact Nat.pos_of_ne_zero hw₁
      exact lt_of_lt_of_le hQab
        (Finset.single_le_sum (f := fun x ↦ Q.mat x b) (fun _ _ ↦ Nat.zero_le _) ha)

private noncomputable def admBwdToAct (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) (v : V_M) :
    Q.activeVerts (admBwdPart hN t).1 := by
  classical
  let P := (admBwdPart hN t).1
  let eParts := admBwdPartsEquiv hN t
  exact if hv : ∃ s : ↥t.Λ, v = t.pos s then
    ⟨Sum.inl (eParts hv.choose.1), (admBwd_inl_active_iff hN hM t hv.choose.1).mpr hv.choose.2⟩
  else
    let u : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v, fun s hs ↦ hv ⟨s, hs⟩⟩
    let x := t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))
    have hx : x ∉ P.support := fun hm ↦ (admBwd_mem_support_iff hN t x).mp hm ⟨u, by simp [x]⟩
    ⟨Sum.inr ⟨x, hx⟩, inr_mem_activeVerts_of_noIsolated hQ P ⟨x, hx⟩⟩

private lemma admBwdToAct_pos (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) (s : ↥t.Λ) :
    admBwdToAct hN hM hQ t (t.pos s) =
      ⟨Sum.inl (admBwdPartsEquiv hN t s.1), (admBwd_inl_active_iff hN hM t s.1).mpr s.2⟩ := by
  classical
  have hv : ∃ r : ↥t.Λ, t.pos s = t.pos r := ⟨s, rfl⟩
  dsimp only [admBwdToAct]; simp only [hv, ↓reduceDIte]
  have hch : hv.choose = s := t.pos.injective hv.choose_spec.symm
  exact Subtype.ext (congrArg (fun r : ↥t.Λ ↦ (Sum.inl (admBwdPartsEquiv hN t r.1) :
    BlockQuotVert (admBwdPart hN t).1)) hch)

private lemma admBwdToAct_unins (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M)
    (u : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s}) :
    (admBwdToAct hN hM hQ t u.1).1 =
      Sum.inr ⟨t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u)),
        fun hm ↦ (admBwd_mem_support_iff hN t _).mp hm ⟨u, by simp⟩⟩ := by
  classical
  have hv : ¬ ∃ r : ↥t.Λ, u.1 = t.pos r := fun ⟨r, hr⟩ ↦ u.2 r hr
  dsimp only [admBwdToAct]; simp only [hv, ↓reduceDIte]

omit [DecidableEq V_Q] in
private lemma admBwd_sum_block_unins (t : InsertFactorTuple Q N_fam M) (s : ↥t.Λ)
    (u : {x : V_M // ∀ r : ↥t.Λ, x ≠ t.pos r}) :
    (∑ w : W_N s.1, t.ι.splitExt s u w) =
      ∑ a ∈ admBwdBlockQ t s.1, Q.mat a (t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))) := by
  calc (∑ w : W_N s.1, t.ι.splitExt s u w)
      _ = ∑ w : W_N s.1, Q.mat ((admBwdBlockIso t s.1).toEquiv w).1
            (t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))) :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [admBwdBlockIso_apply, matrixIso_map_mat_symm t.φ_Q]
          simp only [bwdVert, s.2, ↓reduceDIte, SymMat.sum_mat_inr_inr,
            SymMat.insertMulti_mat_inl_inr]
      _ = ∑ a : admBwdBlockQ t s.1, Q.mat a.1 (t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))) :=
        Fintype.sum_equiv (admBwdBlockIso t s.1).toEquiv _ _ fun _ ↦ rfl
      _ = ∑ a ∈ admBwdBlockQ t s.1, Q.mat a (t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))) :=
        Finset.sum_coe_sort (admBwdBlockQ t s.1)
          (fun a ↦ Q.mat a (t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u))))

private noncomputable def admBwdQuotIsoInv (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) :
    MatrixIso M (Q.contractAdm (admBwdPart hN t).1) := by
  classical
  let P := (admBwdPart hN t).1
  let eParts := admBwdPartsEquiv hN t
  let toAct := admBwdToAct hN hM hQ t
  have htoAct_bij : Function.Bijective toAct := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · dsimp only [toAct] at h
      by_cases h1 : ∃ s : ↥t.Λ, v₁ = t.pos s <;> by_cases h2 : ∃ s : ↥t.Λ, v₂ = t.pos s
      · obtain ⟨s₁, rfl⟩ := h1; obtain ⟨s₂, rfl⟩ := h2
        rw [admBwdToAct_pos, admBwdToAct_pos] at h
        exact congrArg t.pos
          (Subtype.ext (eParts.injective (Sum.inl.inj (congrArg Subtype.val h))))
      · obtain ⟨s₁, rfl⟩ := h1
        let u₂ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₂, fun s hs ↦ h2 ⟨s, hs⟩⟩
        have heq := congrArg Subtype.val h
        rw [congrArg Subtype.val (admBwdToAct_pos hN hM hQ t s₁),
          admBwdToAct_unins hN hM hQ t u₂] at heq
        exact (Sum.inl_ne_inr heq).elim
      · obtain ⟨s₂, rfl⟩ := h2
        let u₁ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₁, fun s hs ↦ h1 ⟨s, hs⟩⟩
        have heq := congrArg Subtype.val h
        rw [admBwdToAct_unins hN hM hQ t u₁,
          congrArg Subtype.val (admBwdToAct_pos hN hM hQ t s₂)] at heq
        exact (Sum.inr_ne_inl heq).elim
      · let u₁ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₁, fun s hs ↦ h1 ⟨s, hs⟩⟩
        let u₂ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₂, fun s hs ↦ h2 ⟨s, hs⟩⟩
        have heq := congrArg Subtype.val h
        rw [admBwdToAct_unins hN hM hQ t u₁, admBwdToAct_unins hN hM hQ t u₂] at heq
        have hsub : t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u₁)) =
            t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u₂)) := congrArg Subtype.val (Sum.inr.inj heq)
        exact congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj (t.φ_Q.toEquiv.symm.injective hsub)))
    · cases z with
      | inl B =>
        have hB : eParts (eParts.symm B) = B := eParts.apply_symm_apply B
        have hj : eParts.symm B ∈ t.Λ :=
          (admBwd_inl_active_iff hN hM t (eParts.symm B)).mp (hB.symm ▸ hz)
        refine ⟨t.pos ⟨eParts.symm B, hj⟩, ?_⟩
        dsimp only [toAct]; rw [admBwdToAct_pos]
        exact Subtype.ext (congrArg Sum.inl (eParts.apply_symm_apply B))
      | inr x =>
        cases hq : t.φ_Q.toEquiv x.1 with
        | inl p =>
          exfalso; exact x.2 (P.mem_support_iff.mpr ⟨admBwdBlockQ t p.1.1,
            Finset.mem_image_of_mem _ (Finset.mem_univ _),
            (mem_admBwdBlockQ_iff t p.1.1 x.1).mpr ⟨p.2, by simp [bwdVert, p.1.2, hq]⟩⟩)
        | inr z' => cases z' with
          | inl p =>
            exfalso; exact x.2 (P.mem_support_iff.mpr ⟨admBwdBlockQ t p.1.1,
              Finset.mem_image_of_mem _ (Finset.mem_univ _),
              (mem_admBwdBlockQ_iff t p.1.1 x.1).mpr ⟨p.2, by simp [bwdVert, p.1.2, hq]⟩⟩)
          | inr u =>
            refine ⟨u.1, Subtype.ext ?_⟩
            dsimp only [toAct]; rw [admBwdToAct_unins hN hM hQ t u]
            exact congrArg Sum.inr (Subtype.ext (by simp [← hq]))
  refine { toEquiv := Equiv.ofBijective toAct htoAct_bij, map_mat := fun v₁ v₂ ↦ ?_ }
  rw [SymMat.contractAdm_mat]
  change M.mat v₁ v₂ = (Q.contractBlocks P).mat (admBwdToAct hN hM hQ t v₁).1
    (admBwdToAct hN hM hQ t v₂).1
  by_cases h1 : ∃ s : ↥t.Λ, v₁ = t.pos s <;> by_cases h2 : ∃ s : ↥t.Λ, v₂ = t.pos s
  · obtain ⟨s₁, rfl⟩ := h1; obtain ⟨s₂, rfl⟩ := h2
    rw [admBwdToAct_pos, admBwdToAct_pos]
    by_cases hs : s₁ = s₂
    · subst hs; simp
    · have hne : (Sum.inl (eParts s₁.1) : BlockQuotVert P) ≠ Sum.inl (eParts s₂.1) :=
        fun e ↦ hs (Subtype.ext (eParts.injective (Sum.inl.inj e)))
      rw [SymMat.contractBlocks_mat_ne Q P hne, blockFiber_inl, blockFiber_inl,
        ← t.ι.sum_splitCross s₁ s₂]
      calc ∑ w₁ : W_N s₁.1, ∑ w₂ : W_N s₂.1, t.ι.splitCross s₁ s₂ w₁ w₂
          _ = ∑ w₁ : W_N s₁.1, ∑ w₂ : W_N s₂.1,
                Q.mat ((admBwdBlockIso t s₁.1).toEquiv w₁).1
                  ((admBwdBlockIso t s₂.1).toEquiv w₂).1 :=
            Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ by
              rw [admBwdBlockIso_apply, admBwdBlockIso_apply, matrixIso_map_mat_symm t.φ_Q]
              simp only [bwdVert, s₁.2, s₂.2, ↓reduceDIte, SymMat.sum_mat_inr_inr,
                SymMat.insertMulti_mat_inl_ne _ _ _ _ hs]
          _ = ∑ a : admBwdBlockQ t s₁.1, ∑ b : admBwdBlockQ t s₂.1, Q.mat a.1 b.1 :=
            Fintype.sum_equiv (admBwdBlockIso t s₁.1).toEquiv _ _ fun _ ↦
              Fintype.sum_equiv (admBwdBlockIso t s₂.1).toEquiv _ _ fun _ ↦ rfl
          _ = ∑ a ∈ admBwdBlockQ t s₁.1, ∑ b ∈ admBwdBlockQ t s₂.1, Q.mat a b := by
            rw [← Finset.sum_coe_sort (admBwdBlockQ t s₁.1)]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_coe_sort (admBwdBlockQ t s₂.1) _
  · obtain ⟨s₁, rfl⟩ := h1
    let u₂ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₂, fun s hs ↦ h2 ⟨s, hs⟩⟩
    rw [admBwdToAct_pos, admBwdToAct_unins hN hM hQ t u₂,
      SymMat.contractBlocks_mat_ne Q P Sum.inl_ne_inr, blockFiber_inl, blockFiber_inr,
      ← t.ι.sum_splitExt s₁ u₂, admBwd_sum_block_unins t s₁ u₂]
    simp only [Finset.sum_singleton]; rfl
  · obtain ⟨s₂, rfl⟩ := h2
    let u₁ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₁, fun s hs ↦ h1 ⟨s, hs⟩⟩
    rw [admBwdToAct_unins hN hM hQ t u₁, admBwdToAct_pos,
      SymMat.contractBlocks_mat_ne Q P Sum.inr_ne_inl, blockFiber_inr, blockFiber_inl, M.mat_symm,
      ← t.ι.sum_splitExt s₂ u₁, admBwd_sum_block_unins t s₂ u₁]
    change _ = ∑ x ∈ ({_} : Finset V_Q), ∑ b ∈ admBwdBlockQ t s₂.1, Q.mat x b
    rw [Finset.sum_singleton]
    refine Finset.sum_congr rfl fun _ _ ↦ Q.mat_symm _ _
  · let u₁ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₁, fun s hs ↦ h1 ⟨s, hs⟩⟩
    let u₂ : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s} := ⟨v₂, fun s hs ↦ h2 ⟨s, hs⟩⟩
    rw [admBwdToAct_unins hN hM hQ t u₁, admBwdToAct_unins hN hM hQ t u₂,
      SymMat.contractBlocks_mat_inr_inr, matrixIso_map_mat_symm t.φ_Q,
      SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inr_inr]

private lemma admBwdQuotIsoInv_apply_pos (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) (s : ↥t.Λ) :
    ((admBwdQuotIsoInv hN hM hQ t).toEquiv (t.pos s)).1 = Sum.inl (admBwdPartsEquiv hN t s.1) :=
  congrArg Subtype.val (admBwdToAct_pos hN hM hQ t s)

private lemma admBwdQuotIsoInv_apply_unins (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M)
    (u : {x : V_M // ∀ s : ↥t.Λ, x ≠ t.pos s}) :
    ((admBwdQuotIsoInv hN hM hQ t).toEquiv u.1).1 =
      Sum.inr ⟨t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u)),
        fun hm ↦ (admBwd_mem_support_iff hN t _).mp hm ⟨u, by simp⟩⟩ :=
  admBwdToAct_unins hN hM hQ t u

private noncomputable def admBwd (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) : AdmFactorTriple Q N_fam M :=
  ⟨admBwdPart hN t,
   (sigmaSumIsoOfFibers (B_fam := fun B : (admBwdPart hN t).1.parts ↦ Q.submat B.1)
     (admBwdPartsEquiv hN t) fun j ↦ admBwdBlockIso t j).symm,
   (admBwdQuotIsoInv hN hM hQ t).symm⟩

private lemma admBwd_φ_N_symm_apply (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) (j : S_N) (w : W_N j) :
    (admBwd hN hM hQ t).φ_N.toEquiv.symm ⟨j, w⟩ =
      ⟨admBwdPartsEquiv hN t j, (admBwdBlockIso t j).toEquiv w⟩ := by
  change ((sigmaSumIsoOfFibers (B_fam := fun B : (admBwdPart hN t).1.parts ↦ Q.submat B.1)
      (admBwdPartsEquiv hN t) fun k ↦ admBwdBlockIso t k).symm.toEquiv.symm) ⟨j, w⟩ = _
  rw [MatrixIso.symm_toEquiv, Equiv.symm_symm]
  exact sigmaSumIsoOfFibers_apply (B_fam := fun B : (admBwdPart hN t).1.parts ↦ Q.submat B.1)
    (admBwdPartsEquiv hN t) (fun k ↦ admBwdBlockIso t k) j w

omit [Fintype V_Q] [DecidableEq V_Q] in
private lemma sigmaParts_ext {I : Finset (Finset V_Q)} {p q : Σ C : I, C.1}
    (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨⟨B₁, hB₁⟩, ⟨x₁, hx₁⟩⟩; rcases q with ⟨⟨B₂, hB₂⟩, ⟨x₂, hx₂⟩⟩
  dsimp only at h1 h2; subst h1 h2; rfl

private lemma admBwd_left_inv (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) (hQ : Q.NoIsolated)
    (t : AdmFactorTriple Q N_fam M) : admBwd hN hM hQ (admFwd hN hQ t) = t := by
  classical
  let s := admFwd hN hQ t
  let eP := admFwdEquiv hN t
  have hfwd_bwd : ∀ j w, s.φ_Q.toEquiv.symm (bwdVert s j w) =
      ((admFwdBlockIso hN t j).toEquiv.symm w).1 := fun j w ↦ by
    by_cases hj : j ∈ s.Λ
    · simp only [bwdVert, hj, ↓reduceDIte]; exact admFwd_φ_Q_symm_inr_inl hN hQ t ⟨j, hj⟩ w
    · simp only [bwdVert, hj, ↓reduceDIte]; exact admFwd_φ_Q_symm_inl hN hQ t ⟨j, hj⟩ w
  have hblk : ∀ j : S_N, admBwdBlockQ s j = (eP.symm j).1 := fun j ↦ by
    ext v; rw [mem_admBwdBlockQ_iff]; constructor
    · rintro ⟨w, hw⟩
      have hvw : v = s.φ_Q.toEquiv.symm (bwdVert s j w) :=
        (s.φ_Q.toEquiv.symm_apply_eq.mpr hw.symm).symm
      rw [hfwd_bwd] at hvw; exact hvw ▸ ((admFwdBlockIso hN t j).toEquiv.symm w).2
    · intro hv; refine ⟨(admFwdBlockIso hN t j).toEquiv ⟨v, hv⟩, ?_⟩
      apply s.φ_Q.toEquiv.symm.injective; rw [Equiv.symm_apply_apply, hfwd_bwd]
      rw [Equiv.symm_apply_apply]
  have hP_eq : admBwdPart hN s = t.P := Subtype.ext <| PartialPartition.ext <| by
    ext B; change B ∈ Finset.univ.image (admBwdBlockQ s) ↔ B ∈ t.P.1.parts
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hblk]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eP.symm j).2,
      fun hB ↦ ⟨eP ⟨B, hB⟩, congrArg Subtype.val (eP.symm_apply_apply ⟨B, hB⟩)⟩⟩
  refine admFactorTriple_eq_of_eq (admBwd hN hM hQ s) t hP_eq ?_ ?_ ?_
  · intro B hB₁ hB₂ x
    let j := eP ⟨B, hB₂⟩
    apply (admBwd hN hM hQ s).φ_N.toEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hBj : (admBwdPartsEquiv hN s j).1 = B := by
      change admBwdBlockQ s j = B; rw [hblk j]
      exact congrArg Subtype.val (eP.symm_apply_apply ⟨B, hB₂⟩)
    let x' : (eP.symm j).1 :=
      ⟨x.1, (congrArg Subtype.val (eP.symm_apply_apply ⟨B, hB₂⟩)).symm ▸ x.2⟩
    let w : W_N j := (admFwdBlockIso hN t j).toEquiv x'
    have htN : t.φ_N.toEquiv ⟨⟨B, hB₂⟩, x⟩ = ⟨j, w⟩ := by
      have hxEq : (⟨⟨B, hB₂⟩, x⟩ : Σ C : t.P.1.parts, C.1) = ⟨eP.symm j, x'⟩ :=
        sigmaParts_ext (congrArg Subtype.val (eP.symm_apply_apply ⟨B, hB₂⟩)).symm rfl
      rw [hxEq]
      exact (sigma_fst_eq_mk ((sigmaSumExtractEquiv_fst (adm_parts_isConn t.P) hN t.φ_N
        (eP.symm j) x').trans (eP.apply_symm_apply j))).symm
    have hsym : (admBwd hN hM hQ s).φ_N.toEquiv.symm ⟨j, w⟩ = ⟨⟨B, hB₁⟩, x⟩ := by
      refine (admBwd_φ_N_symm_apply hN hM hQ s j w).trans (sigmaParts_ext hBj ?_)
      rw [admBwdBlockIso_apply, hfwd_bwd]
      exact congrArg Subtype.val ((admFwdBlockIso hN t j).toEquiv.symm_apply_apply x')
    exact (htN ▸ hsym).symm
  · intro B hB₁ hB₂ ha₁ ha₂
    let Ψ := admBwdQuotIsoInv hN hM hQ s
    apply Ψ.toEquiv.injective
    have hL : Ψ.toEquiv ((admBwd hN hM hQ s).φ_M.toEquiv ⟨Sum.inl ⟨B, hB₁⟩, ha₁⟩) =
        ⟨Sum.inl ⟨B, hB₁⟩, ha₁⟩ := by
      change Ψ.toEquiv (Ψ.symm.toEquiv _) = _; rw [MatrixIso.symm_toEquiv]
      exact Ψ.toEquiv.apply_symm_apply _
    let j := eP ⟨B, hB₂⟩
    have hj : j ∈ s.Λ := (mem_admFwdLambda_iff hN t j).mpr <| by
      have hsub : eP.symm j = ⟨B, hB₂⟩ := eP.symm_apply_apply ⟨B, hB₂⟩
      exact hsub ▸ ha₂
    have hpos : s.pos ⟨j, hj⟩ = t.φ_M.toEquiv ⟨Sum.inl ⟨B, hB₂⟩, ha₂⟩ := by
      change admFwdPos hN t ⟨j, hj⟩ = _; rw [admFwdPos_apply]
      congr 1; exact Subtype.ext (congrArg Sum.inl (eP.symm_apply_apply ⟨B, hB₂⟩))
    have hR : (Ψ.toEquiv (t.φ_M.toEquiv ⟨Sum.inl ⟨B, hB₂⟩, ha₂⟩)).1 = Sum.inl ⟨B, hB₁⟩ := by
      rw [← hpos, admBwdQuotIsoInv_apply_pos]
      apply congrArg Sum.inl; apply Subtype.ext
      change admBwdBlockQ s j = B; rw [hblk j]
      exact congrArg Subtype.val (eP.symm_apply_apply ⟨B, hB₂⟩)
    exact hL.trans (Subtype.ext hR.symm)
  · intro v hv₁ hv₂ ha₁ ha₂
    let Ψ := admBwdQuotIsoInv hN hM hQ s
    apply Ψ.toEquiv.injective
    have hL : Ψ.toEquiv ((admBwd hN hM hQ s).φ_M.toEquiv ⟨Sum.inr ⟨v, hv₁⟩, ha₁⟩) =
        ⟨Sum.inr ⟨v, hv₁⟩, ha₁⟩ := by
      change Ψ.toEquiv (Ψ.symm.toEquiv _) = _; rw [MatrixIso.symm_toEquiv]
      exact Ψ.toEquiv.apply_symm_apply _
    let u : {x : V_M // ∀ r : ↥s.Λ, x ≠ s.pos r} := admFwdUninsEquiv hN hQ t ⟨v, hv₂⟩
    have hu : u.1 = t.φ_M.toEquiv ⟨Sum.inr ⟨v, hv₂⟩, ha₂⟩ := rfl
    have hR : (Ψ.toEquiv (t.φ_M.toEquiv ⟨Sum.inr ⟨v, hv₂⟩, ha₂⟩)).1 = Sum.inr ⟨v, hv₁⟩ := by
      have h1 := admBwdQuotIsoInv_apply_unins hN hM hQ s u
      change (Ψ.toEquiv u.1).1 = _ at h1
      rw [← hu, h1]
      apply congrArg Sum.inr; apply Subtype.ext
      exact (admFwd_φ_Q_symm_inr_inr hN hQ t u).trans
        (congrArg Subtype.val ((admFwdUninsEquiv hN hQ t).symm_apply_apply ⟨v, hv₂⟩))
    exact hL.trans (Subtype.ext hR.symm)

private lemma admBwd_right_inv (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated)
    (hQ : Q.NoIsolated) (t : InsertFactorTuple Q N_fam M) :
    admFwd hN hQ (admBwd hN hM hQ t) = t := by
  classical
  let b := admBwd hN hM hQ t
  let eB := admFwdEquiv hN b
  let eParts := admBwdPartsEquiv hN t
  let Φ : MatrixIso (SymMat.sigmaSum N_fam)
      (SymMat.sigmaSum fun C : (admBwdPart hN t).1.parts ↦ Q.submat C.1) :=
    sigmaSumIsoOfFibers eParts fun k ↦ admBwdBlockIso t k
  have heB : ∀ j : S_N, eB.symm j = eParts j := fun j ↦ by
    apply eB.injective; rw [eB.apply_symm_apply]
    obtain ⟨w₀⟩ := (hN j).nontrivial.to_nonempty
    have h1 := sigmaSumExtractEquiv_fst (adm_parts_isConn b.P) hN b.φ_N (eParts j)
      ((admBwdBlockIso t j).toEquiv w₀)
    have h2 : b.φ_N.toEquiv ⟨eParts j, (admBwdBlockIso t j).toEquiv w₀⟩ = ⟨j, w₀⟩ := by
      change Φ.symm.toEquiv (Φ.toEquiv ⟨j, w₀⟩) = ⟨j, w₀⟩
      rw [MatrixIso.symm_toEquiv]; exact Φ.toEquiv.symm_apply_apply ⟨j, w₀⟩
    exact (congrArg Sigma.fst h2).symm.trans h1
  have hblk_val : ∀ (j : S_N) (w : W_N j),
      ((admFwdBlockIso hN b j).toEquiv.symm w).1 =
        ((admBwdBlockIso t j).toEquiv w).1 := fun j w ↦ by
    have h1 : (⟨(admFwdEquiv hN b).symm j, (admFwdBlockIso hN b j).toEquiv.symm w⟩ :
        Σ C : (admBwdPart hN t).1.parts, C.1) = b.φ_N.toEquiv.symm ⟨j, w⟩ :=
      admFwdBlockIso_symm_apply hN b j w
    exact congrArg (fun p : Σ C : (admBwdPart hN t).1.parts, C.1 ↦ p.2.1)
      (h1.trans (admBwd_φ_N_symm_apply hN hM hQ t j w))
  have hΛ : (admFwd hN hQ b).Λ = t.Λ := by
    ext j; change j ∈ admFwdLambda hN b ↔ j ∈ t.Λ
    rw [mem_admFwdLambda_iff, heB]; exact admBwd_inl_active_iff hN hM t j
  have hpos : ∀ (j : S_N) (hj₁ : j ∈ (admFwd hN hQ b).Λ) (hj₂ : j ∈ t.Λ),
      (admFwd hN hQ b).pos ⟨j, hj₁⟩ = t.pos ⟨j, hj₂⟩ := fun j hj₁ hj₂ ↦ by
    let Ψ := admBwdQuotIsoInv hN hM hQ t
    apply Ψ.toEquiv.injective
    have hL : (Ψ.toEquiv ((admFwd hN hQ b).pos ⟨j, hj₁⟩)).1 = Sum.inl (eParts j) := by
      have hpos_b : (admFwd hN hQ b).pos ⟨j, hj₁⟩ =
          Ψ.symm.toEquiv ⟨Sum.inl (eB.symm j), (mem_admFwdLambda_iff hN b j).mp hj₁⟩ :=
        admFwdPos_apply hN b ⟨j, hj₁⟩
      rw [hpos_b, MatrixIso.symm_toEquiv, Ψ.toEquiv.apply_symm_apply]
      exact congrArg (fun C : b.P.1.parts ↦ (Sum.inl C : BlockQuotVert b.P.1)) (heB j)
    have hR : (Ψ.toEquiv (t.pos ⟨j, hj₂⟩)).1 = Sum.inl (eParts j) :=
      admBwdQuotIsoInv_apply_pos hN hM hQ t ⟨j, hj₂⟩
    exact Subtype.ext (hL.trans hR.symm)
  have hUnins : ∀ (u₁ : {v : V_M // ∀ s : ↥(admFwd hN hQ b).Λ, v ≠ (admFwd hN hQ b).pos s})
      (u₂ : {v : V_M // ∀ s : ↥t.Λ, v ≠ t.pos s}), u₁.1 = u₂.1 →
      ((admFwdUninsEquiv hN hQ b).symm u₁).1 = t.φ_Q.toEquiv.symm (Sum.inr (Sum.inr u₂)) := by
    intro u₁ u₂ hu
    have h1 := admFwdUninsEquiv_symm_eq hN hQ b u₁
    have h2 : b.φ_M.toEquiv.symm u₁.1 = (admBwdQuotIsoInv hN hM hQ t).toEquiv u₂.1 := by
      change (admBwdQuotIsoInv hN hM hQ t).symm.toEquiv.symm u₁.1 = _
      rw [MatrixIso.symm_toEquiv, Equiv.symm_symm, hu]
    rw [h2] at h1
    have h3 := (congrArg Subtype.val h1).trans (admBwdQuotIsoInv_apply_unins hN hM hQ t u₂)
    exact congrArg Subtype.val (Sum.inr.inj h3)
  refine insertFactorTuple_eq_of_eq (admFwd hN hQ b) t hΛ hpos ?_ ?_ ?_ ?_ ?_
  · intro j hj₁ hj₂ u₁ u₂ hu w
    change Q.mat ((admFwdBlockIso hN b j).toEquiv.symm w).1
        ((admFwdUninsEquiv hN hQ b).symm u₁).1 = t.ι.splitExt ⟨j, hj₂⟩ u₂ w
    rw [hblk_val j w, admBwdBlockIso_apply]
    simp only [bwdVert, hj₂, ↓reduceDIte]
    rw [hUnins u₁ u₂ hu, matrixIso_map_mat_symm t.φ_Q, SymMat.sum_mat_inr_inr,
      SymMat.insertMulti_mat_inl_inr]
  · intro j₁ j₂ hj₁ hj₁' hj₂ hj₂' w₁ w₂
    by_cases hjj : j₁ = j₂
    · subst hjj
      exact (MultiDecompMap.splitCross_self (admFwd hN hQ b).ι
        (⟨j₁, hj₁⟩ : ↥(admFwd hN hQ b).Λ) w₁ w₂).trans
        (MultiDecompMap.splitCross_self t.ι (⟨j₁, hj₁'⟩ : ↥t.Λ) w₁ w₂).symm
    · have hne₁ : (⟨j₁, hj₁⟩ : ↥(admFwd hN hQ b).Λ) ≠ ⟨j₂, hj₂⟩ :=
        fun e ↦ hjj (congrArg Subtype.val e)
      have hne₂ : (⟨j₁, hj₁'⟩ : ↥t.Λ) ≠ ⟨j₂, hj₂'⟩ :=
        fun e ↦ hjj (congrArg Subtype.val e)
      rw [admFwd_splitCross_ne hN hQ b hne₁ w₁ w₂, hblk_val j₁ w₁, hblk_val j₂ w₂,
        admBwdBlockIso_apply, admBwdBlockIso_apply]
      simp only [bwdVert, hj₁', hj₂', ↓reduceDIte]
      rw [matrixIso_map_mat_symm t.φ_Q, SymMat.sum_mat_inr_inr,
        SymMat.insertMulti_mat_inl_ne _ _ _ _ hne₂]
  · intro j _ hj₂ w
    rw [admFwd_φ_Q_symm_inl, hblk_val j w, admBwdBlockIso_apply]
    simp only [bwdVert, hj₂, ↓reduceDIte]
  · intro j _ hj₂ w
    rw [admFwd_φ_Q_symm_inr_inl, hblk_val j w, admBwdBlockIso_apply]
    simp only [bwdVert, hj₂, ↓reduceDIte]
  · intro u₁ u₂ hu; rw [admFwd_φ_Q_symm_inr_inr]; exact hUnins u₁ u₂ hu

end AdmBijection

/-- Exact orbit-stabilizer bijection between admissible quotient factorizations
`AdmFactorTriple Q N_fam M` and multi-vertex insertion data `InsertFactorTuple Q N_fam M`. -/
noncomputable def admPartitionInsertEquiv {S_N V_M V_Q : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [Fintype V_Q] [DecidableEq V_Q] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {Q : SymMat V_Q} {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) (hQ : Q.NoIsolated) :
    AdmFactorTriple Q N_fam M ≃ InsertFactorTuple Q N_fam M where
  toFun := admFwd hN hQ
  invFun := admBwd hN hM hQ
  left_inv := admBwd_left_inv hN hM hQ
  right_inv := admBwd_right_inv hN hM hQ

end Papers.arxiv_2309_05009
