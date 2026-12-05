module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13700.Defs
public import Papers.arxiv_2308_13700.GraphStates

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entanglement Bounds: Cut-Rank, Schmidt-Rank, and Theorem 3

Formalizes Section 4.3 of `arXiv:2308.13700` (`main.tex:214-229`):

- **Reduced density matrix rank & Schmidt number**: `rank_reducedDensityMatrix_eq_schmidtNumber`
  and `schmidtNumber_graphState_eq_two_pow_cutRank` ($\mathrm{rank}(\rho_X) = 2^{\rho_G(X)}$,
  proved via character orthogonality over $\mathbb{F}_2$).
- **Equation (2) (`main.tex:225`, Dahlberg–Helsen–Wehner / Hein–Eisert–Briegel)**:
  `schmidtRank_graphState_eq_cutRank` ($r_G(X) = \rho_G(X)$) and
  `avgSchmidtRank_eq_avgCutRank` ($\mathbb{E}_r(G) = \mathbb{E}\rho(G)$, `main.tex:227`).
- **Theorem 3 (`main.tex:216-224`, sharp repair + edgeless counterexample)**:
  `cutRank_le_scNumber`, `avgCutRank_le_scNumber`, `avgCutRank_lt_scNumber`,
  `avgSchmidtRank_lt_scNumber` ($\mathbb{c}_2(G) > \mathbb{E}_r(G)$ for $G \ne \bot$), and
  `not_avgSchmidtRank_lt_scNumber_bot` showing the necessity of `G ≠ ⊥`.
-/

public section

namespace Papers.arxiv_2308_13700

open scoped Matrix

private lemma zmod2_eq_zero_or_one_ent (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma finrank_sup_le_add_ent {K : Type*} [DivisionRing K] {M : Type*} [AddCommGroup M]
    [Module K M] [Module.Finite K M] (S T : Submodule K M) :
    Module.finrank K ↥(S ⊔ T) ≤ Module.finrank K S + Module.finrank K T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  omega

variable {V : Type*}

/-- Helper: for any complex matrix `M`, `rank (M * Mᴴ) = rank M`. -/
private lemma rank_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : (M * Mᴴ).rank = M.rank := by
  classical
  have hker : LinearMap.ker (M * Mᴴ).mulVecLin =
      LinearMap.ker Mᴴ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have hdot : star v ⬝ᵥ ((M * Mᴴ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      have hnorm : star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) = 0 := by
        rw [← Matrix.mulVec_mulVec] at hdot
        have h1 : star v ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ v)) =
            (star v ᵥ* M) ⬝ᵥ (Mᴴ *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
        have h2 : star v ᵥ* M = star (Mᴴ *ᵥ v) := by
          ext j
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
        rw [h1, h2] at hdot
        exact hdot
      ext j
      have hsum : ((∑ i : n, ‖(Mᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum]
        convert hnorm using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
        push_cast
        rfl
      have hsum_re : ∑ i : n, ‖(Mᴴ *ᵥ v) i‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hsum
      have h0 : ‖(Mᴴ *ᵥ v) j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum_re j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · intro hv
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (M * Mᴴ).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Mᴴ.mulVecLin
  rw [hker] at h1
  have hrank_eq : (M * Mᴴ).rank = Mᴴ.rank := by
    change Module.finrank ℂ (LinearMap.range (M * Mᴴ).mulVecLin) =
      Module.finrank ℂ (LinearMap.range Mᴴ.mulVecLin)
    omega
  rw [hrank_eq, ← Matrix.rank_transpose M]
  have hconj_eq : Mᴴ = Mᵀ.map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj_eq]
  let conjEquiv : (n → ℂ) ≃ₛₗ[starRingEnd ℂ] (n → ℂ) :=
    { toFun := fun f i ↦ starRingEnd ℂ (f i)
      invFun := fun f i ↦ starRingEnd ℂ (f i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun _ ↦ by ext i; simp
      right_inv := fun _ ↦ by ext i; simp }
  let conjEquivM : (m → ℂ) ≃ₛₗ[starRingEnd ℂ] (m → ℂ) :=
    { toFun := fun f i ↦ starRingEnd ℂ (f i)
      invFun := fun f i ↦ starRingEnd ℂ (f i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun _ ↦ by ext i; simp
      right_inv := fun _ ↦ by ext i; simp }
  have hrange : LinearMap.range (Mᵀ.map (starRingEnd ℂ)).mulVecLin =
      (LinearMap.range Mᵀ.mulVecLin).map conjEquiv.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Mᵀ *ᵥ conjEquivM x, ⟨conjEquivM x, rfl⟩, ?_⟩
      ext i
      simp [conjEquiv, conjEquivM, Matrix.mulVec, dotProduct, map_sum]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨conjEquivM x, ?_⟩
      ext i
      simp [conjEquiv, conjEquivM, Matrix.mulVec, dotProduct, map_sum]
  change Module.finrank ℂ (LinearMap.range (Mᵀ.map (starRingEnd ℂ)).mulVecLin) =
    Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin)
  rw [hrange]
  let e := conjEquiv.submoduleMap (LinearMap.range Mᵀ.mulVecLin)
  let b := Module.finBasis ℂ (LinearMap.range Mᵀ.mulVecLin)
  have hind : LinearIndependent ℂ (fun i ↦ e (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : e (∑ i, (starRingEnd ℂ) (g i) • b i) = 0 := by
      rw [map_sum]
      simpa only [map_smulₛₗ, RingHomCompTriple.comp_apply, Complex.conj_conj,
        RingHom.id_apply] using hg
    have hsum0 : ∑ i, (starRingEnd ℂ) (g i) • b i = 0 := e.injective (by simpa using h0)
    intro i
    have hgi := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum0 i
    simpa using congrArg (starRingEnd ℂ) hgi
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i ↦ e (b i)) := by
    intro y _
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx := b.sum_repr x
    rw [← hx, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin))) ℂ
      (Submodule.map (conjEquiv : (n → ℂ) →ₛₗ[starRingEnd ℂ] (n → ℂ))
        (LinearMap.range Mᵀ.mulVecLin)) :=
    Module.Basis.mk hind hspan
  exact (Module.finrank_eq_card_basis b').trans (Fintype.card_fin _)

/-- The rank of the reduced density matrix `reducedDensityMatrix ψ X` equals `schmidtNumber ψ X`
for every pure state `ψ`. -/
theorem rank_reducedDensityMatrix_eq_schmidtNumber [Fintype V] [DecidableEq V]
    (ψ : EuclideanSpace ℂ (V → Bool)) (X : Set V) [DecidablePred (· ∈ X)] :
    (reducedDensityMatrix ψ X).rank = schmidtNumber ψ X := by
  rw [reducedDensityMatrix_eq_mul_conjTranspose, schmidtNumber_eq]
  exact rank_mul_conjTranspose (bipartiteMatrix ψ X)

/-- Character orthogonality on `κ → ZMod 2`: for `w : κ → ZMod 2`,
`∑ y : κ → ZMod 2, (-1) ^ (w ⬝ᵥ y).val = if w = 0 then 2 ^ |κ| else 0`. -/
theorem sum_zmod2_char {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ZMod 2) :
    (∑ y : κ → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ y).val) =
      if w = 0 then (2 : ℂ) ^ Fintype.card κ else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [Finset.sum_const, ZMod.card]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ k : κ, w k = 1 := by
      by_contra hall; push Not at hall
      apply hw; ext k
      rcases zmod2_eq_zero_or_one_ent (w k) with h0 | h1
      · exact h0
      · exact (hall k h1).elim
    obtain ⟨k, hk⟩ := hex
    let flip : (κ → ZMod 2) ≃ (κ → ZMod 2) := Equiv.addRight (Pi.single k (1 : ZMod 2))
    have hneg : ∀ y : κ → ZMod 2,
        (-1 : ℂ) ^ (w ⬝ᵥ flip y).val = -((-1 : ℂ) ^ (w ⬝ᵥ y).val) := by
      intro y
      have hdot : w ⬝ᵥ flip y = w ⬝ᵥ y + 1 := by
        change w ⬝ᵥ (y + Pi.single k 1) = w ⬝ᵥ y + 1
        rw [dotProduct_add]
        congr 1
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk]
      rw [hdot]
      rcases zmod2_eq_zero_or_one_ent (w ⬝ᵥ y) with hc | hc <;> rw [hc]
      · norm_num [ZMod.val_zero, ZMod.val_one]
      · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
        norm_num [ZMod.val_zero, ZMod.val_one]
    have hsum_eq : (∑ y : κ → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ y).val) =
        -(∑ y : κ → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ y).val) := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      simp [hneg, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ y : κ → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ y).val) = 0 := by
      linear_combination hsum_eq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Rank of the binary Fourier/character matrix `H_B(x, y) = (-1)^(x ⬝ᵥ B *ᵥ y)` over `ℂ` equals
`2 ^ B.rank`. -/
private lemma rank_binaryCharMatrix {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (B : Matrix α β (ZMod 2)) :
    (Matrix.of fun (x : α → ZMod 2) (y : β → ZMod 2) ↦
      (-1 : ℂ) ^ (x ⬝ᵥ (B *ᵥ y)).val).rank = 2 ^ B.rank := by
  classical
  let H : Matrix (α → ZMod 2) (β → ZMod 2) ℂ :=
    Matrix.of fun x y ↦ (-1 : ℂ) ^ (x ⬝ᵥ (B *ᵥ y)).val
  let χ : (β → ZMod 2) → ((β → ZMod 2) → ℂ) := fun w y ↦ (-1 : ℂ) ^ (w ⬝ᵥ y).val
  let W : Submodule (ZMod 2) (β → ZMod 2) := LinearMap.range Bᵀ.mulVecLin
  have hrow : ∀ x : α → ZMod 2, H.row x = χ (Bᵀ *ᵥ x) := by
    intro x
    ext y
    simp only [H, χ, Matrix.row_apply, Matrix.of_apply]
    have hdot : x ⬝ᵥ (B *ᵥ y) = (Bᵀ *ᵥ x) ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hdot]
  have hrange : LinearMap.range Hᵀ.mulVecLin = Submodule.span ℂ (Set.range fun w : W ↦ χ w.1) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hmul : Hᵀ *ᵥ c = ∑ x : α → ZMod 2, c x • H.row x := by
        ext y; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      change Hᵀ *ᵥ c ∈ _
      rw [hmul]
      refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
      rw [hrow x]
      exact Submodule.subset_span ⟨⟨Bᵀ *ᵥ x, ⟨x, rfl⟩⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨w, x, rfl⟩, rfl⟩
      refine ⟨Pi.single x 1, ?_⟩
      ext y
      change (Hᵀ *ᵥ Pi.single x 1) y = χ (Bᵀ *ᵥ x) y
      rw [← hrow x]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hindep : LinearIndependent ℂ (fun w : W ↦ χ w.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w₀
    have heval : ∑ y : β → ZMod 2, χ w₀.1 y * (∑ w : W, c w • χ w.1) y = 0 := by
      rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at heval
    rw [Finset.sum_comm] at heval
    have hinner : ∀ w : W,
        (∑ y : β → ZMod 2, χ w₀.1 y * (c w * χ w.1 y)) =
          c w * if w = w₀ then (2 : ℂ) ^ Fintype.card β else 0 := by
      intro w
      have h1 : (∑ y : β → ZMod 2, χ w₀.1 y * (c w * χ w.1 y)) =
          c w * ∑ y : β → ZMod 2, (-1 : ℂ) ^ ((w₀.1 + w.1) ⬝ᵥ y).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [χ, add_dotProduct]
        have hpow : (-1 : ℂ) ^ (w₀.1 ⬝ᵥ y).val * (-1 : ℂ) ^ (w.1 ⬝ᵥ y).val =
            (-1 : ℂ) ^ (w₀.1 ⬝ᵥ y + w.1 ⬝ᵥ y).val := by
          rcases zmod2_eq_zero_or_one_ent (w₀.1 ⬝ᵥ y) with ha | ha <;>
            rcases zmod2_eq_zero_or_one_ent (w.1 ⬝ᵥ y) with hb | hb <;> rw [ha, hb]
          · norm_num [ZMod.val_zero]
          · norm_num [ZMod.val_zero, ZMod.val_one]
          · norm_num [ZMod.val_zero, ZMod.val_one]
          · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
            norm_num [ZMod.val_zero, ZMod.val_one]
        rw [← hpow]; ring
      rw [h1, sum_zmod2_char]
      have hzero_iff : (w₀.1 + w.1 = 0) ↔ w = w₀ := by
        constructor
        · intro h
          apply Subtype.ext; ext j
          have hj := congrFun h j
          simp only [Pi.add_apply, Pi.zero_apply] at hj
          rcases zmod2_eq_zero_or_one_ent (w.1 j) with ha | ha <;>
            rcases zmod2_eq_zero_or_one_ent (w₀.1 j) with hb | hb <;> simp_all
        · rintro rfl
          ext j; simp only [Pi.add_apply, Pi.zero_apply]
          rcases zmod2_eq_zero_or_one_ent (w.1 j) with ha | ha
          · simp [ha]
          · simp [ha]; rfl
      simp only [hzero_iff]
    simp only [hinner] at heval
    rw [Finset.sum_eq_single w₀] at heval
    · simp only [↓reduceIte] at heval
      exact (mul_eq_zero.mp heval).resolve_right (pow_ne_zero _ (by norm_num))
    · intro w _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ w₀)).elim
  have hHrank : H.rank = Fintype.card W := by
    rw [← Matrix.rank_transpose H]
    change Module.finrank ℂ (LinearMap.range Hᵀ.mulVecLin) = Fintype.card W
    rw [hrange, finrank_span_eq_card hindep]
  have hWcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    simpa [Nat.card_eq_fintype_card, ZMod.card] using h
  have hWdim : Module.finrank (ZMod 2) W = B.rank := by
    simpa [W, Matrix.rank] using Matrix.rank_transpose B
  rw [hHrank, hWcard, hWdim]

private def boolFunEquivZMod2 (α : Type*) : (α → Bool) ≃ (α → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun z ↦ decide (z = 1)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun z ↦ by fin_cases z <;> rfl }

/-- **Dahlberg–Helsen–Wehner / Hein–Eisert–Briegel (`main.tex:225`)**:
For any graph state `|G⟩` and bipartition `(X, V \ X)`, the Schmidt number (and reduced density
matrix rank) equals $2^{\rho_G(X)}$, where $\rho_G(X)$ is `SimpleGraph.cutRank G X`. -/
theorem schmidtNumber_graphState_eq_two_pow_cutRank [Fintype V] (G : SimpleGraph V) (X : Set V) :
    schmidtNumber (graphState G) X = 2 ^ G.cutRank X := by
  classical
  rw [schmidtNumber_eq, SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank]
  let B : Matrix X ↥Xᶜ (ZMod 2) := G.cutMatrix (ZMod 2) X
  let c : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ ^ Fintype.card V := by positivity
    change (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ) ≠ 0
    exact_mod_cast hpos.ne'
  let dX : (X → Bool) → ℂ := fun x ↦ c * graphPhase (G.induce X) x
  let dY : (↥Xᶜ → Bool) → ℂ := fun y ↦ graphPhase (G.induce Xᶜ) y
  let H : Matrix (X → Bool) (↥Xᶜ → Bool) ℂ :=
    Matrix.of fun x y ↦ (-1 : ℂ) ^ (boolFunEquivZMod2 X x ⬝ᵥ (B *ᵥ boolFunEquivZMod2 ↥Xᶜ y)).val
  have hfactor : bipartiteMatrix (graphState G) X =
      Matrix.diagonal dX * H * Matrix.diagonal dY := by
    ext x y
    simp only [bipartiteMatrix_apply, graphState_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq', H, Matrix.of_apply, dX, dY, c]
    let z := combineBipartite X x y
    let E_XX := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ X
    let E_CC := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∉ X
    let E_XC := G.edgeFinset.filter fun e ↦ (∃ w ∈ e, w ∈ X) ∧ (∃ w ∈ e, w ∉ X)
    have hdisj1 : Disjoint E_XX E_CC := Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ by
      induction e using Sym2.ind with
      | _ a b => exact h2 a (Sym2.mem_mk_left a b) (h1 a (Sym2.mem_mk_left a b))
    have hdisj2 : Disjoint (E_XX ∪ E_CC) E_XC := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
          obtain ⟨w, hw, hwn⟩ := h2.2; exact hwn (h1 w hw),
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
          obtain ⟨w, hw, hwm⟩ := h2.1; exact h1 w hw hwm⟩
    have hunion : E_XX ∪ E_CC ∪ E_XC = G.edgeFinset := by
      ext e
      simp only [E_XX, E_CC, E_XC, Finset.mem_union, Finset.mem_filter]
      induction e using Sym2.ind with
      | _ a b =>
        by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
        · constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; left; left; refine ⟨h, fun w hw ↦ ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; right; exact ⟨h, ⟨a, Sym2.mem_mk_left a b, ha⟩, ⟨b, Sym2.mem_mk_right a b, hb⟩⟩
        · constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; right; exact ⟨h, ⟨b, Sym2.mem_mk_right a b, hb⟩, ⟨a, Sym2.mem_mk_left a b, ha⟩⟩
        · constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; left; right; refine ⟨h, fun w hw ↦ ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    have hphase_split : graphPhase G z =
        (-1 : ℂ) ^ (E_XX.filter fun e ↦ ∀ w ∈ e, z w = true).card *
        (-1 : ℂ) ^ (E_CC.filter fun e ↦ ∀ w ∈ e, z w = true).card *
        (-1 : ℂ) ^ (E_XC.filter fun e ↦ ∀ w ∈ e, z w = true).card := by
      rw [graphPhase_eq, ← pow_add, ← pow_add]
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj1)),
        ← Finset.filter_union]
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj2)),
        ← Finset.filter_union, hunion]
    have hXX : (E_XX.filter fun e ↦ ∀ w ∈ e, z w = true).card =
        ((G.induce X).edgeFinset.filter fun e ↦ ∀ w ∈ e, x w = true).card := by
      refine (Finset.card_bij (fun (e : Sym2 X) _ ↦ e.map Subtype.val) ?_ ?_ ?_).symm
      · intro e he
        simp only [E_XX, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨⟨he.1, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
          · rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact a.2
            · exact b.2
          · rcases Sym2.mem_iff.mp hw with rfl | rfl
            · simpa [z, combineBipartite_of_mem X x y a.2] using he.2 a (Sym2.mem_mk_left a b)
            · simpa [z, combineBipartite_of_mem X x y b.2] using he.2 b (Sym2.mem_mk_right a b)
      · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        simp only [E_XX, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∈ X := he.1.2 a (Sym2.mem_mk_left a b)
          have hb : b ∈ X := he.1.2 b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨he.1.1, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · simpa [z, combineBipartite_of_mem X x y ha] using he.2 a (Sym2.mem_mk_left a b)
          · simpa [z, combineBipartite_of_mem X x y hb] using he.2 b (Sym2.mem_mk_right a b)
    have hCC : (E_CC.filter fun e ↦ ∀ w ∈ e, z w = true).card =
        ((G.induce Xᶜ).edgeFinset.filter fun e ↦ ∀ w ∈ e, y w = true).card := by
      refine (Finset.card_bij (fun (e : Sym2 ↥Xᶜ) _ ↦ e.map Subtype.val) ?_ ?_ ?_).symm
      · intro e he
        simp only [E_CC, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨⟨he.1, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
          · rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact a.2
            · exact b.2
          · rcases Sym2.mem_iff.mp hw with rfl | rfl
            · simpa [z, combineBipartite_of_notMem X x y a.2] using he.2 a (Sym2.mem_mk_left a b)
            · simpa [z, combineBipartite_of_notMem X x y b.2] using he.2 b (Sym2.mem_mk_right a b)
      · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        simp only [E_CC, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∉ X := he.1.2 a (Sym2.mem_mk_left a b)
          have hb : b ∉ X := he.1.2 b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨he.1.1, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · simpa [z, combineBipartite_of_notMem X x y ha] using he.2 a (Sym2.mem_mk_left a b)
          · simpa [z, combineBipartite_of_notMem X x y hb] using he.2 b (Sym2.mem_mk_right a b)
    have hXC_card : (E_XC.filter fun e ↦ ∀ w ∈ e, z w = true).card =
        (Finset.univ.filter fun p : X × ↥Xᶜ ↦
          G.Adj p.1.1 p.2.1 ∧ x p.1 = true ∧ y p.2 = true).card := by
      refine (Finset.card_bij (fun (p : X × ↥Xᶜ) _ ↦ s(p.1.1, p.2.1)) ?_ ?_ ?_).symm
      · intro p hp
        simp only [E_XC, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at hp ⊢
        refine ⟨⟨hp.1, ⟨p.1.1, Sym2.mem_mk_left _ _, p.1.2⟩,
          ⟨p.2.1, Sym2.mem_mk_right _ _, p.2.2⟩⟩, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · simpa [z, combineBipartite_of_mem X x y p.1.2] using hp.2.1
        · simpa [z, combineBipartite_of_notMem X x y p.2.2] using hp.2.2
      · intro p₁ _ p₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        · exact (p₂.2.2 (h1 ▸ p₁.1.2)).elim
      · intro e he
        simp only [E_XC, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          by_cases ha : a ∈ X
          · have hb : b ∉ X := by
              obtain ⟨w, hw, hwn⟩ := he.1.2.2
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact (hwn ha).elim
              · exact hwn
            refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨he.1.1, ?_, ?_⟩
            · simpa [z, combineBipartite_of_mem X x y ha] using he.2 a (Sym2.mem_mk_left a b)
            · simpa [z, combineBipartite_of_notMem X x y hb] using he.2 b (Sym2.mem_mk_right a b)
          · have hb : b ∈ X := by
              obtain ⟨w, hw, hwm⟩ := he.1.2.1
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact (ha hwm).elim
              · exact hwm
            refine ⟨(⟨b, hb⟩, ⟨a, ha⟩), ?_, Sym2.eq_swap⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨he.1.1.symm, ?_, ?_⟩
            · simpa [z, combineBipartite_of_mem X x y hb] using he.2 b (Sym2.mem_mk_right a b)
            · simpa [z, combineBipartite_of_notMem X x y ha] using he.2 a (Sym2.mem_mk_left a b)
    have hXC_zmod : ((E_XC.filter fun e ↦ ∀ w ∈ e, z w = true).card : ZMod 2) =
        boolFunEquivZMod2 X x ⬝ᵥ (B *ᵥ boolFunEquivZMod2 ↥Xᶜ y) := by
      rw [hXC_card, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [B, SimpleGraph.cutMatrix_apply, boolFunEquivZMod2, Equiv.piCongrRight_apply,
        Equiv.coe_fn_mk]
      by_cases hadj : G.Adj u.1 v.1 <;> cases hxu : x u <;> cases hyv : y v <;>
        simp [hadj, hxu, hyv]
    have hXC_pow : (-1 : ℂ) ^ (E_XC.filter fun e ↦ ∀ w ∈ e, z w = true).card =
        (-1 : ℂ) ^ (boolFunEquivZMod2 X x ⬝ᵥ (B *ᵥ boolFunEquivZMod2 ↥Xᶜ y)).val := by
      have hmod : (E_XC.filter fun e ↦ ∀ w ∈ e, z w = true).card % 2 =
          (boolFunEquivZMod2 X x ⬝ᵥ (B *ᵥ boolFunEquivZMod2 ↥Xᶜ y)).val := by
        rw [← hXC_zmod, ZMod.val_natCast]
      rw [← Nat.div_add_mod (E_XC.filter fun e ↦ ∀ w ∈ e, z w = true).card 2, hmod, pow_add,
        pow_mul]
      norm_num
    change graphPhase G z * c = c * graphPhase (G.induce X) x *
        (-1 : ℂ) ^ (boolFunEquivZMod2 X x ⬝ᵥ (B *ᵥ boolFunEquivZMod2 ↥Xᶜ y)).val *
        graphPhase (G.induce Xᶜ) y
    rw [hphase_split, hXX, hCC, hXC_pow, graphPhase_eq (G.induce X), graphPhase_eq (G.induce Xᶜ)]
    ring
  rw [hfactor]
  have hdX_ne : ∀ x : X → Bool, dX x ≠ 0 := fun x ↦ by
    refine mul_ne_zero hc_ne ?_
    intro h0
    have h := norm_graphPhase (G.induce X) x
    rw [h0, norm_zero] at h
    norm_num at h
  have hdY_ne : ∀ y : ↥Xᶜ → Bool, dY y ≠ 0 := fun y ↦ by
    intro h0
    dsimp only [dY] at h0
    have h := norm_graphPhase (G.induce Xᶜ) y
    rw [h0, norm_zero] at h
    norm_num at h
  have hrank_eq : (Matrix.diagonal dX * H * Matrix.diagonal dY).rank = H.rank := by
    have hleft : ∀ M : Matrix (X → Bool) (↥Xᶜ → Bool) ℂ,
        (Matrix.diagonal dX * M).rank = M.rank := by
      intro M
      let eL : ((X → Bool) → ℂ) ≃ₗ[ℂ] ((X → Bool) → ℂ) :=
        { toFun := (Matrix.diagonal dX).mulVecLin
          invFun := (Matrix.diagonal fun x ↦ (dX x)⁻¹).mulVecLin
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _
          left_inv := fun v ↦ by
            change Matrix.diagonal (fun x ↦ (dX x)⁻¹) *ᵥ (Matrix.diagonal dX *ᵥ v) = v
            rw [Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
            ext x; simp [Matrix.mulVec_diagonal, hdX_ne x]
          right_inv := fun v ↦ by
            change Matrix.diagonal dX *ᵥ (Matrix.diagonal (fun x ↦ (dX x)⁻¹) *ᵥ v) = v
            rw [Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
            ext x; simp [Matrix.mulVec_diagonal, hdX_ne x] }
      have hcomp : (Matrix.diagonal dX * M).mulVecLin = eL.toLinearMap.comp M.mulVecLin := by
        apply LinearMap.ext; intro v; ext x; simp [eL, Matrix.mulVec_mulVec]
      change Module.finrank ℂ (LinearMap.range (Matrix.diagonal dX * M).mulVecLin) =
        Module.finrank ℂ (LinearMap.range M.mulVecLin)
      rw [hcomp, LinearMap.range_comp]
      exact LinearEquiv.finrank_map_eq eL _
    have hright : ∀ M : Matrix (X → Bool) (↥Xᶜ → Bool) ℂ,
        (M * Matrix.diagonal dY).rank = M.rank := by
      intro M
      have hsurj : Function.Surjective (Matrix.diagonal dY).mulVecLin := fun v ↦
        ⟨Matrix.diagonal (fun y ↦ (dY y)⁻¹) *ᵥ v, by
          change Matrix.diagonal dY *ᵥ (Matrix.diagonal (fun y ↦ (dY y)⁻¹) *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
          ext y; simp [Matrix.mulVec_diagonal, hdY_ne y]⟩
      have hcomp : (M * Matrix.diagonal dY).mulVecLin =
          M.mulVecLin.comp (Matrix.diagonal dY).mulVecLin := by
        apply LinearMap.ext; intro v; ext x; simp [Matrix.mulVec_mulVec]
      change Module.finrank ℂ (LinearMap.range (M * Matrix.diagonal dY).mulVecLin) =
        Module.finrank ℂ (LinearMap.range M.mulVecLin)
      rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
    rw [hright, hleft]
  rw [hrank_eq]
  let H' : Matrix (X → ZMod 2) (↥Xᶜ → ZMod 2) ℂ :=
    Matrix.of fun x y ↦ (-1 : ℂ) ^ (x ⬝ᵥ (B *ᵥ y)).val
  have hreindex : H = H'.submatrix (boolFunEquivZMod2 X) (boolFunEquivZMod2 ↥Xᶜ) := by
    ext x y; rfl
  rw [hreindex, Matrix.rank_submatrix H' (boolFunEquivZMod2 X) (boolFunEquivZMod2 ↥Xᶜ)]
  exact rank_binaryCharMatrix B

/-- **Equation (2) (`main.tex:225`, Dahlberg–Helsen–Wehner 2018)**:
The Schmidt-rank $r_G(X)$ of a graph state $|G\rangle$ across any bipartition $(X, V \setminus X)$
equals the binary cut-rank $\rho_G(X)$. -/
theorem schmidtRank_graphState_eq_cutRank [Fintype V] (G : SimpleGraph V) (X : Set V) :
    schmidtRank (graphState G) X = G.cutRank X := by
  rw [schmidtRank_eq, schmidtNumber_graphState_eq_two_pow_cutRank, Nat.log_pow (by omega)]

/-- The expected Schmidt-rank equals the expected cut-rank (`main.tex:227`). -/
theorem avgSchmidtRank_eq_avgCutRank [Fintype V] (G : SimpleGraph V) :
    avgSchmidtRank G = avgCutRank G := by
  rw [avgSchmidtRank_eq, avgCutRank_eq]
  congr 1
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [schmidtRank_graphState_eq_cutRank]

/-- Every cut-rank $\rho_G(X)$ is bounded above by the subgraph complementation number
$\mathbb{c}_2(G)$. -/
theorem cutRank_le_scNumber [Finite V] (G : SimpleGraph V) (X : Set V) :
    G.cutRank X ≤ scNumber G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
  rw [isSCSystem_iff] at hS
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank, ← hcard]
  have hcut_eq : G.cutMatrix (ZMod 2) X =
      ∑ A ∈ S, Matrix.vecMulVec (fun u : X ↦ if u.1 ∈ A then (1 : ZMod 2) else 0)
        (fun v : ↥Xᶜ ↦ if v.1 ∈ A then (1 : ZMod 2) else 0) := by
    ext u v
    have huv : u.1 ≠ v.1 := fun h ↦ v.2 (h ▸ u.2)
    rw [SimpleGraph.cutMatrix_apply]
    have h1 := scSystemGraph_adjMatrix_zmod2 S huv
    rw [SimpleGraph.adjMatrix_apply] at h1
    simp only [hS] at h1
    simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply] using h1
  rw [hcut_eq]
  have hrank_one : ∀ (v : X → ZMod 2) (w : ↥Xᶜ → ZMod 2), (Matrix.vecMulVec v w).rank ≤ 1 := by
    intro v w
    have hle : LinearMap.range (Matrix.vecMulVec v w).mulVecLin ≤ Submodule.span (ZMod 2) {v} := by
      rintro _ ⟨x, rfl⟩
      have hmul : Matrix.vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          mul_assoc]
        rw [← Finset.mul_sum, mul_comm]
      change Matrix.vecMulVec v w *ᵥ x ∈ _
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hle).trans (by
      simpa using finrank_span_le_card ({v} : Set (X → ZMod 2)))
  have hrank_add : ∀ A B : Matrix X ↥Xᶜ (ZMod 2), (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    have hle : LinearMap.range (A + B).mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      change (A + B) *ᵥ x ∈ _
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    exact (Submodule.finrank_mono hle).trans (finrank_sup_le_add_ent _ _)
  suffices ∀ T : Finset (Finset V),
      (∑ A ∈ T, Matrix.vecMulVec (fun u : X ↦ if u.1 ∈ A then (1 : ZMod 2) else 0)
        (fun v : ↥Xᶜ ↦ if v.1 ∈ A then (1 : ZMod 2) else 0)).rank ≤ T.card from
    this S
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty]
    have h0 : (0 : Matrix X ↥Xᶜ (ZMod 2)).rank = 0 := by
      rw [Matrix.rank, Submodule.finrank_eq_zero]
      ext x; simp
    exact h0.le
  | insert A T hA ih =>
    rw [Finset.sum_insert hA, Finset.card_insert_of_notMem hA]
    have hone := hrank_one (fun u : X ↦ if u.1 ∈ A then (1 : ZMod 2) else 0)
      (fun v : ↥Xᶜ ↦ if v.1 ∈ A then (1 : ZMod 2) else 0)
    exact (hrank_add _ _).trans (by omega)

/-- For every finite simple graph `G`, $\mathbb{E}\rho(G) \le \mathbb{c}_2(G)$. -/
theorem avgCutRank_le_scNumber [Fintype V] (G : SimpleGraph V) :
    avgCutRank G ≤ (scNumber G : ℝ) := by
  rw [avgCutRank_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  rw [div_le_iff₀ hpos]
  calc ∑ X : Finset V, (G.cutRank (X : Set V) : ℝ)
      ≤ ∑ _X : Finset V, (scNumber G : ℝ) :=
        Finset.sum_le_sum fun X _ ↦ Nat.cast_le.mpr (cutRank_le_scNumber G (X : Set V))
    _ = (scNumber G : ℝ) * (2 : ℝ) ^ Fintype.card V := by
        simp [Finset.sum_const, Fintype.card_finset, mul_comm]

/-- **Nguyen–Oum Inequality (`main.tex:224`, sharp repair)**:
For every finite simple graph `G` with at least one edge (`G ≠ ⊥`),
$\mathbb{E}\rho(G) < \mathbb{c}_2(G)$. -/
theorem avgCutRank_lt_scNumber [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    avgCutRank G < (scNumber G : ℝ) := by
  rw [avgCutRank_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  rw [div_lt_iff₀ hpos]
  have hsc_pos : 0 < scNumber G := Nat.pos_of_ne_zero (mt scNumber_eq_zero_iff.mp hG)
  have hlt : (G.cutRank ((∅ : Finset V) : Set V) : ℝ) < (scNumber G : ℝ) := by
    simp only [Finset.coe_empty, SimpleGraph.cutRank_empty, Nat.cast_zero]
    exact Nat.cast_pos.mpr hsc_pos
  calc ∑ X : Finset V, (G.cutRank (X : Set V) : ℝ)
      < ∑ _X : Finset V, (scNumber G : ℝ) :=
        Finset.sum_lt_sum (fun X _ ↦ Nat.cast_le.mpr (cutRank_le_scNumber G (X : Set V)))
          ⟨∅, Finset.mem_univ ∅, hlt⟩
    _ = (scNumber G : ℝ) * (2 : ℝ) ^ Fintype.card V := by
        simp [Finset.sum_const, Fintype.card_finset, mul_comm]

/-- **Theorem 3 (`main.tex:216-218`, sharp repair)**:
For every finite simple graph `G` with at least one edge (`G ≠ ⊥`),
$\mathbb{E}_r(G) < \mathbb{c}_2(G)$. -/
theorem avgSchmidtRank_lt_scNumber [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    avgSchmidtRank G < (scNumber G : ℝ) := by
  rw [avgSchmidtRank_eq_avgCutRank]
  exact avgCutRank_lt_scNumber hG

/-- **Theorem 3 Counterexample for Edgeless Graphs (`main.tex:216-218`)**:
Without the hypothesis `G ≠ ⊥`, strict inequality fails on edgeless graphs: for
`G = (⊥ : SimpleGraph (Fin 2))`, both `avgSchmidtRank G` and `scNumber G` equal `0`. -/
theorem not_avgSchmidtRank_lt_scNumber_bot :
    ¬ (avgSchmidtRank (⊥ : SimpleGraph (Fin 2)) <
        (scNumber (⊥ : SimpleGraph (Fin 2)) : ℝ)) := by
  rw [avgSchmidtRank_eq_avgCutRank, avgCutRank_eq, scNumber_bot]
  have hzero : ∀ X : Finset (Fin 2), (⊥ : SimpleGraph (Fin 2)).cutRank (X : Set (Fin 2)) = 0 :=
    fun X ↦ SimpleGraph.cutRank_eq_zero_iff.mpr fun _ _ _ _ h ↦ h
  simp [hzero]

end Papers.arxiv_2308_13700
