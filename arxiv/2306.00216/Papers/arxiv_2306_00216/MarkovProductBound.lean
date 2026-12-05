module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Polynomial
public import Papers.arxiv_2306_00216.MarkovBernstein

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# Product Markov Derivative Bound and Cartesian Product Equivalences

Formalization of Lemma 3.2 (`\label{lem3}`, `\eqref{equ6}`), Remark 2 (product case), and
Remark 3 (product Markov/Bernstein characterizations) from `arXiv:2306.00216v1`:

## Main declarations

- `Papers.arxiv_2306_00216.blockPi`, `Papers.arxiv_2306_00216.isMarkovSet_blockPi_iff`,
  `Papers.arxiv_2306_00216.isBernsteinSet_blockPi_iff`,
  `Papers.arxiv_2306_00216.isMarkovSet_pi_iff`, `Papers.arxiv_2306_00216.isBernsteinSet_pi_iff`,
  `Papers.arxiv_2306_00216.isBernsteinSet_pi_of_forall`.
- `Papers.arxiv_2306_00216.IsMarkovSet.supNormOn_multiPDeriv_pi_le`,
  `Papers.arxiv_2306_00216.IsMarkovSet.supNormOn_multiPDeriv_pi_le_of_sum_le`.
- Source correspondence: `main.tex` (lines 236–275); errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib MvPolynomial

section BlockAndProductMarkov

/-- Cartesian product $K_0 \times \dots \times K_{m-1} \subset \mathbb{C}^{\sum_j n_j}$ of block
sets $K_j \subset \mathbb{C}^{n_j}$ indexed via `finSigmaFinEquiv`. -/
def blockPi {m : ℕ} {n : Fin m → ℕ} (K : ∀ j : Fin m, Set (Fin (n j) → ℂ)) :
    Set (Fin (∑ j : Fin m, n j) → ℂ) :=
  {z | ∀ j : Fin m, (fun k : Fin (n j) ↦ z (finSigmaFinEquiv ⟨j, k⟩)) ∈ K j}

private lemma isMarkovSet_mono_params {n : ℕ} {K : Set (Fin n → ℂ)} {M₀ r₀ M r : ℝ}
    (hK : IsMarkovSet K M₀ r₀) (hM : M₀ ≤ M) (hr : r₀ ≤ r) : IsMarkovSet K M r := by
  rcases hK with ⟨hcomp, hne, hM₀, hr₀, hmarkov⟩
  refine ⟨hcomp, hne, lt_of_lt_of_le hM₀ hM, lt_of_lt_of_le hr₀ hr, fun d m P hP ↦
    le_trans (hmarkov d m P hP) (mul_le_mul_of_nonneg_right ?_ (supNormOn_nonneg hcomp hne P))⟩
  cases d with
  | zero =>
    simp [Real.zero_rpow (ne_of_gt hr₀), Real.zero_rpow (ne_of_gt (lt_of_lt_of_le hr₀ hr))]
  | succ d =>
    exact mul_le_mul hM (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos d) hr)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_of_lt (lt_of_lt_of_le hM₀ hM))

private lemma isMarkovSet_of_equiv {N n : ℕ} (e : Fin N ≃ Fin n)
    {S : Set (Fin N → ℂ)} {T : Set (Fin n → ℂ)}
    (hST : ∀ z : Fin N → ℂ, z ∈ S ↔ (fun k : Fin n ↦ z (e.symm k)) ∈ T)
    {M r : ℝ} (hS : IsMarkovSet S M r) : IsMarkovSet T M r := by
  rcases hS with ⟨hS_comp, hS_ne, hM, hr, hmarkov⟩
  let φ : (Fin N → ℂ) → (Fin n → ℂ) := fun z k ↦ z (e.symm k)
  have hT_eq : T = φ '' S := by
    ext w; exact ⟨fun hw ↦ ⟨fun i ↦ w (e i), (hST _).2 (by simpa [φ] using hw),
      funext fun k ↦ by simp [φ]⟩, fun ⟨z, hz, h⟩ ↦ h ▸ (hST z).1 hz⟩
  have hT_comp : IsCompact T := hT_eq ▸ hS_comp.image (continuous_pi fun _ ↦ continuous_apply _)
  have hT_ne : T.Nonempty := hT_eq ▸ hS_ne.image φ
  have hnorm : ∀ R : MvPolynomial (Fin n) ℂ, supNormOn S (rename e.symm R) = supNormOn T R :=
    fun R ↦
    le_antisymm
      ((supNormOn_le_iff hS_comp hS_ne _).2 fun z hz ↦ by
        rw [show eval z (rename e.symm R) = eval (φ z) R by rw [eval_rename]; rfl]
        exact norm_eval_le_supNormOn hT_comp ((hST z).1 hz) R)
      ((supNormOn_le_iff hT_comp hT_ne _).2 fun w hw ↦ by
        rcases hT_eq ▸ hw with ⟨z, hz, rfl⟩
        rw [show eval (φ z) R = eval z (rename e.symm R) by rw [eval_rename]; rfl]
        exact norm_eval_le_supNormOn hS_comp hz _)
  refine ⟨hT_comp, hT_ne, hM, hr, fun d k Q hQ ↦ ?_⟩
  rw [← hnorm (pderiv k Q), ← pderiv_rename e.symm.injective k Q, ← hnorm Q]
  exact hmarkov d (e.symm k) (rename e.symm Q) ((mem_restrictTotalDegree _ _ _).2
    (le_trans (totalDegree_rename_le e.symm Q) ((mem_restrictTotalDegree _ _ _).1 hQ)))

private lemma isMarkovSet_congr_equiv {N n : ℕ} (e : Fin N ≃ Fin n)
    {S : Set (Fin N → ℂ)} {T : Set (Fin n → ℂ)}
    (hST : ∀ z : Fin N → ℂ, z ∈ S ↔ (fun k : Fin n ↦ z (e.symm k)) ∈ T) (M r : ℝ) :
    IsMarkovSet S M r ↔ IsMarkovSet T M r :=
  ⟨isMarkovSet_of_equiv e hST,
    isMarkovSet_of_equiv e.symm fun w ↦ by simpa using (hST fun i ↦ w (e i)).symm⟩

private def insertBlock {m : ℕ} {n : Fin m → ℕ} (z₀ : Fin (∑ j : Fin m, n j) → ℂ)
    (j₀ : Fin m) (w : Fin (n j₀) → ℂ) : Fin (∑ j : Fin m, n j) → ℂ :=
  fun i ↦ if h : (finSigmaFinEquiv.symm i).1 = j₀ then w (h ▸ (finSigmaFinEquiv.symm i).2) else z₀ i

private lemma insertBlock_apply_self {m : ℕ} {n : Fin m → ℕ} (z₀ : Fin (∑ j : Fin m, n j) → ℂ)
    (j₀ : Fin m) (w : Fin (n j₀) → ℂ) (k : Fin (n j₀)) :
    insertBlock z₀ j₀ w (finSigmaFinEquiv ⟨j₀, k⟩) = w k := by
  dsimp only [insertBlock]; rw [finSigmaFinEquiv.symm_apply_apply]; exact dite_eq_left rfl

private lemma insertBlock_self {m : ℕ} {n : Fin m → ℕ}
    (z₀ : Fin (∑ j : Fin m, n j) → ℂ) (j₀ : Fin m) :
    insertBlock z₀ j₀ (fun k ↦ z₀ (finSigmaFinEquiv ⟨j₀, k⟩)) = z₀ := by
  ext i; rw [← finSigmaFinEquiv.apply_symm_apply i]; rcases finSigmaFinEquiv.symm i with ⟨j, k⟩
  by_cases hj : j = j₀
  · subst hj; exact insertBlock_apply_self z₀ j _ k
  · simp [insertBlock, hj]

private lemma insertBlock_mem_blockPi {m : ℕ} {n : Fin m → ℕ}
    {K : ∀ j : Fin m, Set (Fin (n j) → ℂ)} {z₀ : Fin (∑ j : Fin m, n j) → ℂ}
    (hz₀ : z₀ ∈ blockPi K) {j₀ : Fin m} {w : Fin (n j₀) → ℂ} (hw : w ∈ K j₀) :
    insertBlock z₀ j₀ w ∈ blockPi K := fun j ↦ by
  by_cases hj : j = j₀
  · subst hj; simpa [funext (insertBlock_apply_self z₀ j w)] using hw
  · simpa [insertBlock, hj] using hz₀ j

private noncomputable def blockVarPoly {m : ℕ} {n : Fin m → ℕ}
    (z₀ : Fin (∑ j : Fin m, n j) → ℂ) (j₀ : Fin m)
    (i : Fin (∑ j : Fin m, n j)) : MvPolynomial (Fin (n j₀)) ℂ :=
  if h : (finSigmaFinEquiv.symm i).1 = j₀ then
    MvPolynomial.X (h ▸ (finSigmaFinEquiv.symm i).2)
  else MvPolynomial.C (z₀ i)

private lemma pderiv_blockVarPoly {m : ℕ} {n : Fin m → ℕ}
    (z₀ : Fin (∑ j : Fin m, n j) → ℂ) (j₀ : Fin m) (k₀ : Fin (n j₀))
    (i : Fin (∑ j : Fin m, n j)) :
    pderiv k₀ (blockVarPoly z₀ j₀ i) = if i = finSigmaFinEquiv ⟨j₀, k₀⟩ then 1 else 0 := by
  by_cases hi : i = finSigmaFinEquiv ⟨j₀, k₀⟩
  · subst hi; dsimp only [blockVarPoly]
    rw [finSigmaFinEquiv.symm_apply_apply, dite_eq_left rfl]; simp
  · rw [ite_eq_right hi]; unfold blockVarPoly; split_ifs with h
    · refine pderiv_X_of_ne fun hk ↦ hi (finSigmaFinEquiv.symm_apply_eq.1 ?_)
      revert h hk; generalize finSigmaFinEquiv.symm i = p
      rcases p with ⟨j, k⟩; rintro rfl rfl; rfl
    · simp

private noncomputable def restrictBlockPoly {m : ℕ} {n : Fin m → ℕ}
    (z₀ : Fin (∑ j : Fin m, n j) → ℂ) (j₀ : Fin m) :
    MvPolynomial (Fin (∑ j : Fin m, n j)) ℂ →+* MvPolynomial (Fin (n j₀)) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (blockVarPoly z₀ j₀)

private lemma eval_restrictBlockPoly {m : ℕ} {n : Fin m → ℕ} (z₀ : Fin (∑ j : Fin m, n j) → ℂ)
    (j₀ : Fin m) (w : Fin (n j₀) → ℂ) (P : MvPolynomial (Fin (∑ j : Fin m, n j)) ℂ) :
    eval w (restrictBlockPoly z₀ j₀ P) = eval (insertBlock z₀ j₀ w) P := by
  rw [restrictBlockPoly, coe_eval₂Hom, eval_eval₂]
  have hcomp : (eval w).comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n j₀)) ℂ) =
      RingHom.id ℂ := by ext x; simp
  have hvars : (fun i ↦ eval w (blockVarPoly z₀ j₀ i)) = insertBlock z₀ j₀ w := by
    ext i; unfold blockVarPoly insertBlock; split_ifs <;> simp
  rw [hcomp, hvars]; rfl

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) : (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_restrictBlockPoly_le {m : ℕ} {n : Fin m → ℕ}
    (z₀ : Fin (∑ j : Fin m, n j) → ℂ) (j₀ : Fin m)
    (P : MvPolynomial (Fin (∑ j : Fin m, n j)) ℂ) :
    (restrictBlockPoly z₀ j₀ P).totalDegree ≤ P.totalDegree := by
  have hsum : restrictBlockPoly z₀ j₀ P =
      ∑ s ∈ P.support, C (P.coeff s) * s.prod fun i e ↦ blockVarPoly z₀ j₀ i ^ e := by
    conv_lhs => rw [P.as_sum]; simp only [restrictBlockPoly, coe_eval₂Hom, eval₂_sum,
      eval₂_monomial]
  have hvar : ∀ i, (blockVarPoly z₀ j₀ i).totalDegree ≤ 1 := fun i ↦ by
    unfold blockVarPoly; split_ifs; exacts [le_of_eq (MvPolynomial.totalDegree_X _), by simp]
  rw [hsum]; refine totalDegree_sum_le P.support _ P.totalDegree fun s hs ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]; refine le_trans (totalDegree_prod_le s.support _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ ↦ le_trans (MvPolynomial.totalDegree_pow _ _)
    (Nat.mul_le_mul_left _ (hvar i))) ?_
  simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hs

private lemma pderiv_restrictBlockPoly {m : ℕ} {n : Fin m → ℕ} (z₀ : Fin (∑ j : Fin m, n j) → ℂ)
    (j₀ : Fin m) (k₀ : Fin (n j₀)) (P : MvPolynomial (Fin (∑ j : Fin m, n j)) ℂ) :
    pderiv k₀ (restrictBlockPoly z₀ j₀ P) =
      restrictBlockPoly z₀ j₀ (pderiv (finSigmaFinEquiv ⟨j₀, k₀⟩) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [restrictBlockPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hmul : restrictBlockPoly z₀ j₀ (p * X i) =
        restrictBlockPoly z₀ j₀ p * blockVarPoly z₀ j₀ i := by simp [restrictBlockPoly]
    have hX : restrictBlockPoly z₀ j₀ (X i) = blockVarPoly z₀ j₀ i := by simp [restrictBlockPoly]
    rw [hmul, pderiv_mul, hp, pderiv_blockVarPoly z₀ j₀ k₀ i]
    by_cases hi : i = finSigmaFinEquiv ⟨j₀, k₀⟩
    · subst hi; simp [pderiv_X, hX]; ring
    · simp [hi, pderiv_X_of_ne hi, hX]; ring

private lemma isMarkovSet_of_blockPi {m : ℕ} {n : Fin m → ℕ}
    {K : ∀ j : Fin m, Set (Fin (n j) → ℂ)} {M r : ℝ}
    (hK : IsMarkovSet (blockPi K) M r) (j₀ : Fin m) : IsMarkovSet (K j₀) M r := by
  rcases hK with ⟨hK_comp, ⟨z₀, hz₀⟩, hM, hr, hmarkov⟩
  let proj : (Fin (∑ j : Fin m, n j) → ℂ) → (Fin (n j₀) → ℂ) :=
    fun z k ↦ z (finSigmaFinEquiv ⟨j₀, k⟩)
  have hKj_eq : K j₀ = proj '' blockPi K := by
    ext w; exact ⟨fun hw ↦ ⟨insertBlock z₀ j₀ w, insertBlock_mem_blockPi hz₀ hw,
      funext (insertBlock_apply_self z₀ j₀ w)⟩, fun ⟨z, hz, h⟩ ↦ h ▸ hz j₀⟩
  have hKj_comp : IsCompact (K j₀) :=
    hKj_eq ▸ hK_comp.image (continuous_pi fun _ ↦ continuous_apply _)
  have hKj_ne : (K j₀).Nonempty := ⟨proj z₀, hz₀ j₀⟩
  let lift := rename (R := ℂ) (fun k : Fin (n j₀) ↦ finSigmaFinEquiv ⟨j₀, k⟩)
  have hinj : Function.Injective (fun k : Fin (n j₀) ↦ finSigmaFinEquiv ⟨j₀, k⟩) :=
    fun a b hab ↦ by simpa using finSigmaFinEquiv.injective hab
  have hnorm : ∀ Q : MvPolynomial (Fin (n j₀)) ℂ,
      supNormOn (K j₀) Q = supNormOn (blockPi K) (lift Q) := fun Q ↦ le_antisymm
    ((supNormOn_le_iff hKj_comp hKj_ne _).2 fun w hw ↦ by
      have hev : eval w Q = eval (insertBlock z₀ j₀ w) (lift Q) := by
        simp only [lift, eval_rename]
        rw [show (insertBlock z₀ j₀ w ∘ fun k ↦ finSigmaFinEquiv ⟨j₀, k⟩) = w from
          funext (insertBlock_apply_self z₀ j₀ w)]
      exact hev ▸ norm_eval_le_supNormOn hK_comp (insertBlock_mem_blockPi hz₀ hw) _)
    ((supNormOn_le_iff hK_comp ⟨z₀, hz₀⟩ _).2 fun z hz ↦ by
      have hev : eval z (lift Q) = eval (proj z) Q := by simp only [lift, eval_rename]; rfl
      exact hev ▸ norm_eval_le_supNormOn hKj_comp (hz j₀) Q)
  refine ⟨hKj_comp, hKj_ne, hM, hr, fun d k₀ Q hQ ↦ ?_⟩
  rw [hnorm (pderiv k₀ Q), ← pderiv_rename hinj k₀ Q, hnorm Q]
  exact hmarkov d (finSigmaFinEquiv ⟨j₀, k₀⟩) (lift Q) ((mem_restrictTotalDegree _ _ _).2
    (le_trans (totalDegree_rename_le _ Q) ((mem_restrictTotalDegree _ _ _).1 hQ)))

private lemma isMarkovSet_blockPi_of_forall {m : ℕ} {n : Fin m → ℕ}
    {K : ∀ j : Fin m, Set (Fin (n j) → ℂ)} {M r : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hK : ∀ j : Fin m, IsMarkovSet (K j) M r) :
    IsMarkovSet (blockPi K) M r := by
  have hcomp_j : ∀ j : Fin m, IsCompact (K j) := fun j ↦ (hK j).1
  have hne_j : ∀ j : Fin m, (K j).Nonempty := fun j ↦ (hK j).2.1
  let assemble : (∀ j : Fin m, Fin (n j) → ℂ) → (Fin (∑ j : Fin m, n j) → ℂ) :=
    fun w i ↦ w (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
  have hbp_eq : blockPi K = assemble '' Set.univ.pi K := by
    ext z; refine ⟨fun hz ↦ ⟨fun j k ↦ z (finSigmaFinEquiv ⟨j, k⟩), fun j _ ↦ hz j, ?_⟩, ?_⟩
    · ext i; dsimp [assemble]; generalize hp : finSigmaFinEquiv.symm i = p
      rw [(finSigmaFinEquiv.symm_apply_eq).1 hp]
    · rintro ⟨w, hw, rfl⟩ j
      have hfun : (fun k ↦ assemble w (finSigmaFinEquiv ⟨j, k⟩)) = w j := by
        ext k; dsimp [assemble]; rw [finSigmaFinEquiv.symm_apply_apply]
      rw [hfun]; exact hw j trivial
  have hbp_comp : IsCompact (blockPi K) := hbp_eq ▸ (isCompact_univ_pi hcomp_j).image
    (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _))
  have hbp_ne : (blockPi K).Nonempty :=
    ⟨assemble (fun j ↦ (hne_j j).some), hbp_eq ▸ ⟨_, fun j _ ↦ (hne_j j).some_mem, rfl⟩⟩
  refine ⟨hbp_comp, hbp_ne, hM, hr, fun d i₀ P hP ↦
    (supNormOn_le_iff hbp_comp hbp_ne _).2 fun z₀ hz₀ ↦ ?_⟩
  rcases h_eq : finSigmaFinEquiv.symm i₀ with ⟨j₀, k₀⟩
  have hi₀ : i₀ = finSigmaFinEquiv ⟨j₀, k₀⟩ := (finSigmaFinEquiv.symm_apply_eq).1 h_eq
  let Q : MvPolynomial (Fin (n j₀)) ℂ := restrictBlockPoly z₀ j₀ P
  have hQ_deg : Q ∈ restrictTotalDegree (Fin (n j₀)) ℂ d := (mem_restrictTotalDegree _ _ _).2
    (le_trans (totalDegree_restrictBlockPoly_le z₀ j₀ P) ((mem_restrictTotalDegree _ _ _).1 hP))
  have hQ_norm : supNormOn (K j₀) Q ≤ supNormOn (blockPi K) P :=
    (supNormOn_le_iff (hcomp_j j₀) (hne_j j₀) _).2 fun w hw ↦ by
      rw [eval_restrictBlockPoly]
      exact norm_eval_le_supNormOn hbp_comp (insertBlock_mem_blockPi hz₀ hw) P
  rw [← insertBlock_self z₀ j₀, ← eval_restrictBlockPoly, hi₀,
    ← pderiv_restrictBlockPoly z₀ j₀ k₀ P]
  exact le_trans (norm_eval_le_supNormOn (hcomp_j j₀) (hz₀ j₀) _)
    (le_trans ((hK j₀).2.2.2.2 d k₀ Q hQ_deg) (mul_le_mul_of_nonneg_left hQ_norm
      (mul_nonneg (le_of_lt hM) (Real.rpow_nonneg (Nat.cast_nonneg d) r))))

private lemma exists_isMarkovSet_blockPi_fixed_r {m : ℕ} (hm : 1 ≤ m)
    {n : Fin m → ℕ} (K : ∀ j : Fin m, Set (Fin (n j) → ℂ)) (r : ℝ) (hr : 0 < r) :
    (∃ M : ℝ, IsMarkovSet (blockPi K) M r) ↔ ∀ j : Fin m, ∃ M : ℝ, IsMarkovSet (K j) M r := by
  refine ⟨fun ⟨M, hK⟩ j ↦ ⟨M, isMarkovSet_of_blockPi hK j⟩, fun h ↦ ?_⟩
  choose M hK using h
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact ⟨Finset.univ.sup' huniv M, isMarkovSet_blockPi_of_forall
    (lt_of_lt_of_le (hK ⟨0, hm⟩).2.2.1 (Finset.le_sup' M (Finset.mem_univ _))) hr fun j ↦
    isMarkovSet_mono_params (hK j) (Finset.le_sup' M (Finset.mem_univ j)) (le_refl r)⟩

/-- **Remark 3** of `arXiv:2306.00216` (general block dimensions, Markov case):
$K_0 \times \dots \times K_{m-1} \subset \mathbb{C}^{\sum_j n_j}$ ($m \ge 1, n_j \in \mathbb{N}$)
is a Markov set iff every factor $K_j \subset \mathbb{C}^{n_j}$ is a Markov set. -/
theorem isMarkovSet_blockPi_iff {m : ℕ} (hm : 1 ≤ m) (n : Fin m → ℕ)
    (K : ∀ j : Fin m, Set (Fin (n j) → ℂ)) :
    (∃ M r : ℝ, IsMarkovSet (blockPi K) M r) ↔
      ∀ j : Fin m, ∃ M r : ℝ, IsMarkovSet (K j) M r := by
  refine ⟨fun ⟨M, r, hK⟩ j ↦ ⟨M, r, isMarkovSet_of_blockPi hK j⟩, fun h ↦ ?_⟩
  choose M r hK using h
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let rmax : ℝ := Finset.univ.sup' huniv r
  have hrmax : 0 < rmax :=
    lt_of_lt_of_le (hK ⟨0, hm⟩).2.2.2.1 (Finset.le_sup' r (Finset.mem_univ _))
  obtain ⟨Mmax, hbp⟩ := (exists_isMarkovSet_blockPi_fixed_r hm K rmax hrmax).2 fun j ↦
    ⟨M j, isMarkovSet_mono_params (hK j) le_rfl (Finset.le_sup' r (Finset.mem_univ j))⟩
  exact ⟨Mmax, rmax, hbp⟩

/-- **Remark 3** of `arXiv:2306.00216` (general block dimensions, Bernstein case):
$K_0 \times \dots \times K_{m-1} \subset \mathbb{C}^{\sum_j n_j}$ ($m \ge 1, n_j \in \mathbb{N}$)
is a Bernstein set iff every factor $K_j \subset \mathbb{C}^{n_j}$ is a Bernstein set. -/
theorem isBernsteinSet_blockPi_iff {m : ℕ} (hm : 1 ≤ m) (n : Fin m → ℕ)
    (K : ∀ j : Fin m, Set (Fin (n j) → ℂ)) :
    (∃ M : ℝ, IsBernsteinSet (blockPi K) M) ↔ ∀ j : Fin m, ∃ M : ℝ, IsBernsteinSet (K j) M :=
  exists_isMarkovSet_blockPi_fixed_r hm K 1 zero_lt_one

private def coordEquivOne (n : ℕ) : Fin (∑ _ : Fin n, 1) ≃ Fin n :=
  finSigmaFinEquiv.symm.trans
    { toFun := fun p ↦ p.1, invFun := fun j ↦ ⟨j, 0⟩,
      left_inv := fun ⟨_, k⟩ ↦ by rw [Subsingleton.elim k (0 : Fin 1)], right_inv := fun _ ↦ rfl }

private lemma isMarkovSet_onePi_congr {n : ℕ} (K : Fin n → Set ℂ) (M r : ℝ) :
    IsMarkovSet (blockPi (fun j : Fin n ↦ Set.univ.pi fun _ : Fin 1 ↦ K j)) M r ↔
      IsMarkovSet (Set.univ.pi K) M r := by
  refine isMarkovSet_congr_equiv (coordEquivOne n) (fun z ↦ ?_) M r
  refine ⟨fun hz j _ ↦ by simpa [coordEquivOne] using hz j 0 trivial, fun hz j k _ ↦ ?_⟩
  rw [Subsingleton.elim k (0 : Fin 1)]; simpa [coordEquivOne] using hz j trivial

/-- **Remark 3** of `arXiv:2306.00216` (one-dimensional factors, Markov case): for $n \ge 1$,
$K_0 \times \dots \times K_{n-1} \subset \mathbb{C}^n$ is a Markov set iff each $K_j$ is. -/
theorem isMarkovSet_pi_iff {n : ℕ} (hn : 1 ≤ n) (K : Fin n → Set ℂ) :
    (∃ M r : ℝ, IsMarkovSet (Set.univ.pi K) M r) ↔
      ∀ j : Fin n, ∃ M r : ℝ, IsMarkovSet (Set.univ.pi fun _ : Fin 1 ↦ K j) M r := by
  simpa [isMarkovSet_onePi_congr K] using isMarkovSet_blockPi_iff hn (fun _ ↦ 1)
    (fun j : Fin n ↦ Set.univ.pi fun _ : Fin 1 ↦ K j)

/-- **Remark 3** of `arXiv:2306.00216` (one-dimensional factors, Bernstein case): for $n \ge 1$,
$K_0 \times \dots \times K_{n-1} \subset \mathbb{C}^n$ is a Bernstein set iff each $K_j$ is. -/
theorem isBernsteinSet_pi_iff {n : ℕ} (hn : 1 ≤ n) (K : Fin n → Set ℂ) :
    (∃ M : ℝ, IsBernsteinSet (Set.univ.pi K) M) ↔
      ∀ j : Fin n, ∃ M : ℝ, IsBernsteinSet (Set.univ.pi fun _ : Fin 1 ↦ K j) M := by
  have hcongr (M : ℝ) : IsBernsteinSet (blockPi fun j : Fin n ↦ Set.univ.pi fun _ : Fin 1 ↦ K j) M ↔
      IsBernsteinSet (Set.univ.pi K) M := isMarkovSet_onePi_congr K M 1
  simpa only [hcongr] using isBernsteinSet_blockPi_iff hn (fun _ ↦ 1)
    (fun j : Fin n ↦ Set.univ.pi fun _ : Fin 1 ↦ K j)

/-- Uniform-parameter product criterion for Bernstein sets: if each factor $K_j \subset \mathbb{C}$
($n \ge 1$) is a Bernstein set of parameter $M$, then $\prod_j K_j$ is as well. -/
theorem isBernsteinSet_pi_of_forall {n : ℕ} (hn : 1 ≤ n) {K : Fin n → Set ℂ} {M : ℝ}
    (hK : ∀ j : Fin n, IsBernsteinSet (Set.univ.pi fun _ : Fin 1 ↦ K j) M) :
    IsBernsteinSet (Set.univ.pi K) M :=
  (isMarkovSet_onePi_congr K M 1).1 (isMarkovSet_blockPi_of_forall (hK ⟨0,
    hn⟩).2.2.1 zero_lt_one hK)

private lemma isMarkovSet_coord {n : ℕ} {K : Fin n → Set ℂ} {M r : ℝ}
    (hK : IsMarkovSet (Set.univ.pi K) M r) (m : Fin n) :
    IsMarkovSet (Set.univ.pi fun _ : Fin 1 ↦ K m) M r :=
  isMarkovSet_of_blockPi ((isMarkovSet_onePi_congr K M r).2 hK) m

private lemma isCompact_and_nonempty_coord {n : ℕ} {K : Fin n → Set ℂ} {M r : ℝ}
    (hK : IsMarkovSet (Set.univ.pi K) M r) (m : Fin n) : IsCompact (K m) ∧ (K m).Nonempty := by
  rcases isMarkovSet_coord hK m with ⟨hcomp, hne, _⟩
  have hKm_eq : K m = (fun w : Fin 1 → ℂ ↦ w 0) '' (Set.univ.pi fun _ : Fin 1 ↦ K m) := by
    ext z; exact ⟨fun hz ↦ ⟨fun _ ↦ z, fun _ _ ↦ hz, rfl⟩, fun ⟨w, hw, h⟩ ↦ h ▸ hw 0 trivial⟩
  exact ⟨hKm_eq ▸ hcomp.image (continuous_apply 0), ⟨hne.some 0, hne.some_mem 0 trivial⟩⟩

end BlockAndProductMarkov

section HahnBanachProductBound

private def monomCMap (S : Set ℂ) (j : ℕ) : C(↥S, ℂ) where
  toFun x := (x.1 : ℂ) ^ j
  continuous_toFun := continuous_subtype_val.pow j

private noncomputable def evalPolyCMap (S : Set ℂ) (k : ℕ) :
    (Fin (k + 1) → ℂ) →ₗ[ℂ] C(↥S, ℂ) where
  toFun c := ∑ j : Fin (k + 1), c j • monomCMap S j.1
  map_add' c d := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by ext x; simp [Finset.mul_sum, mul_assoc]

private lemma evalPolyCMap_apply (S : Set ℂ) (k : ℕ)
    (c : Fin (k + 1) → ℂ) (x : ↥S) :
    evalPolyCMap S k c x = ∑ j : Fin (k + 1), c j * (x.1 : ℂ) ^ j.1 := by
  dsimp only [evalPolyCMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ContinuousMap.smul_apply, smul_eq_mul]; rfl

private lemma gradedLexIndex_one (j : ℕ) : gradedLexIndex (le_refl 1) j = fun _ : Fin 1 ↦ j := by
  apply gradedLexRank_injective; rw [gradedLexRank_gradedLexIndex, gradedLexRank_def]
  have hbelow : gradedLexBelow (fun _ : Fin 1 ↦ j) = (Finset.range j).image (fun a _ ↦ a) := by
    ext γ; simp only [mem_gradedLexBelow_iff, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · have hle : γ 0 ≤ j := by
        simpa [Fin.multiDegree_def] using multiDegree_le_of_gradedLexLt hlt
      have hne : γ 0 ≠ j := fun heq ↦ by
        have hγ : γ = fun _ : Fin 1 ↦ j := funext fun x ↦ by rw [Subsingleton.elim x 0]; exact heq
        subst hγ; exact Fin.gradedLexLt_irrefl _ hlt
      exact ⟨γ 0, Nat.lt_of_le_of_ne hle hne, funext fun x ↦ by rw [Subsingleton.elim x 0]⟩
    · rintro ⟨a, ha, rfl⟩
      exact gradedLexLt_of_multiDegree_lt (by simpa [Fin.multiDegree_def] using ha)
  rw [hbelow, Finset.card_image_of_injective _ (fun a b h ↦ congr_fun h 0), Finset.card_range]

private lemma exists_coord_markov_functional {S : Set ℂ} {M r : ℝ}
    (hS : IsMarkovSet (Set.univ.pi fun _ : Fin 1 ↦ S) M r) [CompactSpace ↥S] (k : ℕ) :
    ∃ Λ : C(↥S, ℂ) →L[ℂ] ℂ, ‖Λ‖ ≤ M ^ k * ((k.factorial : ℝ) ^ r) ∧
      ∀ j : ℕ, j ≤ k → Λ (monomCMap S j) = if j = k then (k.factorial : ℂ) else 0 := by
  have hS' := hS; rcases hS with ⟨hS_comp, hS_ne, hM, hr, _⟩
  let kFin : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hcoeff_bound : ∀ c : Fin (k + 1) → ℂ,
      ‖c kFin * (k.factorial : ℂ)‖ ≤ M ^ k * ((k.factorial : ℝ) ^ r) * ‖evalPolyCMap S k c‖ := by
    intro c
    let cExt : ℕ → ℂ := fun j ↦ if hj : j < k + 1 then c ⟨j, hj⟩ else 0
    let Q : MvPolynomial (Fin 1) ℂ :=
      ∑ j ∈ Finset.range (k + 1), C (cExt j) * basisMonomial (le_refl 1) j
    have hderiv_eq :
        MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex (le_refl 1) k))
            Q =
          C (c kFin * (k.factorial : ℂ)) := by
      dsimp only [Q]; rw [map_sum, Finset.sum_range_succ]
      have hzero :
          ∑ j ∈ Finset.range k,
            MvPolynomial.multiPDeriv
              (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex (le_refl 1) k))
              (C (cExt j) * basisMonomial (le_refl 1) j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [← smul_eq_C_mul, map_smul, basisMonomial_def,
          multiPDeriv_monomial_eq_zero_of_gradedLexLt
            ((gradedLexIndex_lt_iff (le_refl 1)).1 (Finset.mem_range.1 hj)), smul_zero]
      rw [hzero, zero_add, ← smul_eq_C_mul, map_smul, basisMonomial_def,
        multiPDeriv_monomial_self, smul_eq_C_mul, ← map_mul]
      simp [kFin, gradedLexIndex_one, Fin.multiFactorial_def, cExt]
    have hQ_norm : supNormOn (Set.univ.pi fun _ : Fin 1 ↦ S) Q ≤ ‖evalPolyCMap S k c‖ := by
      refine (supNormOn_le_iff hS_comp hS_ne _).2 fun w hw ↦ ?_
      have heval_Q : eval w Q = (evalPolyCMap S k c) ⟨w 0, hw 0 trivial⟩ := by
        rw [evalPolyCMap_apply]; dsimp only [Q]
        simp only [map_sum, map_mul, eval_C, eval_basisMonomial, gradedLexIndex_one,
          Fin.tupleMonomial_def, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [cExt]; rw [dite_eq_left j.2]
      exact heval_Q ▸ ContinuousMap.norm_coe_le_norm (evalPolyCMap S k c) ⟨w 0, hw 0 trivial⟩
    calc
      ‖c kFin * (k.factorial : ℂ)‖ = supNormOn (Set.univ.pi fun _ : Fin 1 ↦ S)
          (MvPolynomial.multiPDeriv
            (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex (le_refl 1) k)) Q) := by
            rw [hderiv_eq, supNormOn_C hS_comp hS_ne]
      _ ≤ M ^ k * ((k.factorial : ℝ) ^ r) * supNormOn (Set.univ.pi fun _ : Fin 1 ↦ S) Q := by
          dsimp only [Q]
          simpa [gradedLexIndex_one, Fin.multiDegree_def] using
            hS'.supNormOn_multiPDeriv_le_of_sum_le (le_refl 1) k cExt
      _ ≤ M ^ k * ((k.factorial : ℝ) ^ r) * ‖evalPolyCMap S k c‖ := mul_le_mul_of_nonneg_left
          hQ_norm (mul_nonneg (pow_nonneg (le_of_lt hM) k) (Real.rpow_nonneg (Nat.cast_nonneg _) r))
  have hwell : ∀ c₁ c₂ : Fin (k + 1) → ℂ, evalPolyCMap S k c₁ = evalPolyCMap S k c₂ →
      c₁ kFin * (k.factorial : ℂ) = c₂ kFin * (k.factorial : ℂ) := fun c₁ c₂ hceq ↦ by
    have hle := hcoeff_bound (c₁ - c₂)
    rw [map_sub, hceq, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at hle
    simpa [Pi.sub_apply, sub_mul, sub_eq_zero] using hle
  let coeff : LinearMap.range (evalPolyCMap S k) → Fin (k + 1) → ℂ := fun y ↦ Classical.choose y.2
  have hcoeff : ∀ y, evalPolyCMap S k (coeff y) = y.1 := fun y ↦ Classical.choose_spec y.2
  let f₀ : LinearMap.range (evalPolyCMap S k) →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ coeff y kFin * (k.factorial : ℂ)
      map_add' := fun y₁ y₂ ↦ by
        simpa [Pi.add_apply, add_mul] using hwell (coeff (y₁ + y₂)) (coeff y₁ + coeff y₂)
          ((hcoeff (y₁ + y₂)).trans (by rw [map_add, hcoeff y₁, hcoeff y₂]; rfl))
      map_smul' := fun a y ↦ by
        simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hwell (coeff (a • y)) (a • coeff y)
          ((hcoeff (a • y)).trans (by rw [map_smul, hcoeff y]; rfl)) }
  let Ck : ℝ := M ^ k * ((k.factorial : ℝ) ^ r)
  have hCk_nonneg : 0 ≤ Ck :=
    mul_nonneg (pow_nonneg (le_of_lt hM) k) (Real.rpow_nonneg (Nat.cast_nonneg _) r)
  have hf₀_bound : ∀ y : LinearMap.range (evalPolyCMap S k), ‖f₀ y‖ ≤ Ck * ‖y‖ := fun y ↦ by
    simpa [f₀, Ck, hcoeff y] using hcoeff_bound (coeff y)
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ :=
    exists_extension_norm_eq (LinearMap.range (evalPolyCMap S k)) (f₀.mkContinuous Ck hf₀_bound)
  refine ⟨Λ, hΛ_norm ▸ LinearMap.mkContinuous_norm_le f₀ hCk_nonneg hf₀_bound, fun j hj ↦ ?_⟩
  let jFin : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hj_eq : evalPolyCMap S k (Pi.single jFin (1 : ℂ)) = monomCMap S j := by
    ext x; rw [evalPolyCMap_apply]; simp [monomCMap, Pi.single_apply, jFin]
  have hmem : monomCMap S j ∈ LinearMap.range (evalPolyCMap S k) := ⟨Pi.single jFin 1, hj_eq⟩
  have hchoose := hwell (coeff ⟨monomCMap S j, hmem⟩) (Pi.single jFin (1 : ℂ))
    ((hcoeff ⟨monomCMap S j, hmem⟩).trans hj_eq.symm)
  have hsingle : (Pi.single jFin (1 : ℂ) : Fin (k + 1) → ℂ) kFin = if j = k then 1 else 0 := by
    simp [Pi.single_apply, jFin, kFin, Fin.ext_iff, eq_comm]
  rw [hΛ_ext ⟨monomCMap S j, hmem⟩, LinearMap.mkContinuous_apply]
  dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]; rw [hchoose, hsingle]; split_ifs <;> simp

private abbrev PiSet {n : ℕ} (K : Fin n → Set ℂ) : Type := ↥(Set.univ.pi K)

private lemma compactSpace_piSet {n : ℕ} {K : Fin n → Set ℂ} (hK : ∀ m : Fin n, IsCompact (K m)) :
    CompactSpace (PiSet K) := isCompact_iff_compactSpace.mp (isCompact_univ_pi hK)

private def sliceCMap {n : ℕ} {K : Fin (n + 1) → Set ℂ}
    (F : C(PiSet K, ℂ)) (y : PiSet (K ∘ Fin.succ)) : C(↥(K 0), ℂ) where
  toFun x := F ⟨Fin.cons x.1 y.1, fun m _ ↦ Fin.cases x.2 (fun j ↦ y.2 j trivial) m⟩
  continuous_toFun := F.continuous.comp (Continuous.subtype_mk
    (continuous_pi fun m ↦ Fin.cases continuous_subtype_val (fun _ ↦ continuous_const) m) _)

private lemma continuous_sliceCMap {n : ℕ} {K : Fin (n + 1) → Set ℂ}
    [CompactSpace (PiSet K)] [CompactSpace ↥(K 0)] (F : C(PiSet K, ℂ)) :
    Continuous (sliceCMap F) := by
  rw [Metric.continuous_iff]; intro y₀ ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ lt_of_le_of_lt ((ContinuousMap.dist_le (le_of_lt (half_pos hε))).2
    fun x ↦ le_of_lt (hF (lt_of_le_of_lt ?_ hy))) (half_lt_self hε)⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_pi_le_iff dist_nonneg]; intro m
  cases m using Fin.cases with
  | zero => simp [dist_nonneg]
  | succ j => simpa using dist_le_pi_dist y.1 y₀.1 j

private def pushForwardCMap {n : ℕ} {K : Fin (n + 1) → Set ℂ}
    [CompactSpace (PiSet K)] [CompactSpace ↥(K 0)]
    (Λ₀ : C(↥(K 0), ℂ) →L[ℂ] ℂ) (F : C(PiSet K, ℂ)) : C(PiSet (K ∘ Fin.succ), ℂ) where
  toFun y := Λ₀ (sliceCMap F y)
  continuous_toFun := Λ₀.continuous.comp (continuous_sliceCMap F)

private noncomputable def productFunctional :
    ∀ (n : ℕ) (K : Fin n → Set ℂ), (∀ m : Fin n, IsCompact (K m)) →
      (∀ m : Fin n, C(↥(K m), ℂ) →L[ℂ] ℂ) → C(PiSet K, ℂ) →ₗ[ℂ] ℂ
  | 0, _, _, _ =>
    { toFun := fun F ↦ F ⟨Fin.elim0, fun m _ ↦ Fin.elim0 m⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | n + 1, K, hK, Λ =>
    let _ : CompactSpace (PiSet K) := compactSpace_piSet hK
    let _ : CompactSpace ↥(K 0) := isCompact_iff_compactSpace.mp (hK 0)
    let recFn := productFunctional n (K ∘ Fin.succ) (fun m ↦ hK m.succ) (fun m ↦ Λ m.succ)
    { toFun := fun F ↦ recFn (pushForwardCMap (Λ 0) F)
      map_add' := fun F₁ F₂ ↦ by
        rw [show pushForwardCMap (Λ 0) (F₁ + F₂) =
            pushForwardCMap (Λ 0) F₁ + pushForwardCMap (Λ 0) F₂ from
          DFunLike.ext _ _ fun y ↦ map_add (Λ 0) (sliceCMap F₁ y) (sliceCMap F₂ y), map_add]
      map_smul' := fun a F ↦ by
        rw [show pushForwardCMap (Λ 0) (a • F) = a • pushForwardCMap (Λ 0) F from
          DFunLike.ext _ _ fun y ↦ map_smul (Λ 0) a (sliceCMap F y), map_smul]; rfl }

private lemma norm_productFunctional_le :
    ∀ (n : ℕ) (K : Fin n → Set ℂ) (hK : ∀ m : Fin n, IsCompact (K m))
      [CompactSpace (PiSet K)] [∀ m : Fin n, CompactSpace ↥(K m)]
      (Λ : ∀ m : Fin n, C(↥(K m), ℂ) →L[ℂ] ℂ) (F : C(PiSet K, ℂ)),
      ‖productFunctional n K hK Λ F‖ ≤ (∏ m : Fin n, ‖Λ m‖) * ‖F‖
  | 0, _, _, _, _, _, F => by
    simp only [productFunctional, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_zero, one_mul]
    exact ContinuousMap.norm_coe_le_norm F _
  | n + 1, K, hK, _, _, Λ, F => by
    have : CompactSpace (PiSet (K ∘ Fin.succ)) := compactSpace_piSet fun m ↦ hK m.succ
    have : ∀ m : Fin n, CompactSpace ↥((K ∘ Fin.succ) m) :=
      fun m ↦ (inferInstance : CompactSpace ↥(K m.succ))
    have hG_norm : ‖pushForwardCMap (Λ 0) F‖ ≤ ‖Λ 0‖ * ‖F‖ :=
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun y ↦
        le_trans ((Λ 0).le_opNorm _) (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _
          (norm_nonneg F)).2 fun x ↦ ContinuousMap.norm_coe_le_norm F _) (norm_nonneg _))
    rw [Fin.prod_univ_succ, mul_assoc, mul_left_comm]
    exact le_trans (norm_productFunctional_le n _ _ _ _)
      (mul_le_mul_of_nonneg_left hG_norm (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def prodCMap {n : ℕ} (K : Fin n → Set ℂ)
    (f : ∀ m : Fin n, C(↥(K m), ℂ)) : C(PiSet K, ℂ) where
  toFun z := ∏ m : Fin n, f m ⟨z.1 m, z.2 m trivial⟩
  continuous_toFun := continuous_prod_finset Finset.univ _ fun m _ ↦
    (f m).continuous.comp (((continuous_apply m).comp continuous_subtype_val).subtype_mk _)

private lemma productFunctional_prodCMap :
    ∀ (n : ℕ) (K : Fin n → Set ℂ) (hK : ∀ m : Fin n, IsCompact (K m))
      (Λ : ∀ m : Fin n, C(↥(K m), ℂ) →L[ℂ] ℂ) (f : ∀ m : Fin n, C(↥(K m), ℂ)),
      productFunctional n K hK Λ (prodCMap K f) = ∏ m : Fin n, Λ m (f m)
  | 0, _, _, _, _ => by simp [productFunctional, prodCMap]
  | n + 1, K, hK, Λ, f => by
    have : CompactSpace (PiSet K) := compactSpace_piSet hK
    have : CompactSpace ↥(K 0) := isCompact_iff_compactSpace.mp (hK 0)
    have hG : pushForwardCMap (Λ 0) (prodCMap K f) =
        (Λ 0 (f 0)) • prodCMap (K ∘ Fin.succ) (fun m ↦ f m.succ) := by
      ext y
      have hslice : sliceCMap (prodCMap K f) y =
          (prodCMap (K ∘ Fin.succ) (fun m ↦ f m.succ) y) • f 0 := by
        ext x; simp only [sliceCMap, prodCMap, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, Fin.prod_univ_succ]; rw [mul_comm]; rfl
      simp only [pushForwardCMap, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
        hslice, map_smul]; exact mul_comm _ _
    change productFunctional n (K ∘ Fin.succ) (fun m ↦ hK m.succ) (fun m ↦ Λ m.succ)
      (pushForwardCMap (Λ 0) (prodCMap K f)) = ∏ m : Fin (n + 1), Λ m (f m)
    rw [hG, map_smul, smul_eq_mul, productFunctional_prodCMap n, Fin.prod_univ_succ]

private lemma exists_coord_lt_of_gradedLexLt {n : ℕ} {β γ : Fin n → ℕ}
    (hlt : Fin.gradedLexLt β γ) : ∃ m : Fin n, β m < γ m := by
  by_contra hall; push Not at hall
  have hdeg : ∑ m ∈ (Finset.univ : Finset (Fin n)), γ m = ∑ m ∈ Finset.univ, β m :=
    le_antisymm (Finset.sum_le_sum fun m _ ↦ hall m) (multiDegree_le_of_gradedLexLt hlt)
  have heq : γ = β :=
    funext fun m ↦ (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hall i).1 hdeg m (Finset.mem_univ m)
  subst heq; exact Fin.gradedLexLt_irrefl _ hlt

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- **Lemma 3.2 (`\label{lem3}`, eq. `\eqref{equ6}`)** of `arXiv:2306.00216`: if
$K = K_0 \times \dots \times K_{n-1} \subset \mathbb{C}^n$ ($n \ge 1$) is a Markov set of
parameters $(M, r)$, then for every $i \in \mathbb{N}$ and $P \in \mathcal{P}^i$,
$\|D^{\alpha(i)} P\|_K \le M^{|\alpha(i)|} (\alpha(i)!)^r \|P\|_K$. -/
theorem IsMarkovSet.supNormOn_multiPDeriv_pi_le {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → Set ℂ} {M r : ℝ} (hK : IsMarkovSet (Set.univ.pi K) M r)
    (i : ℕ) {P : MvPolynomial (Fin n) ℂ} (hP : IsLeadingMonomialPoly hn i P) :
    supNormOn (Set.univ.pi K)
        (MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P) ≤
      M ^ Fin.multiDegree (gradedLexIndex hn i) *
        ((Fin.multiFactorial (gradedLexIndex hn i) : ℝ) ^ r) *
        supNormOn (Set.univ.pi K) P := by
  have hK_orig := hK; rcases hK with ⟨hK_comp, hK_ne, hM, hr, _⟩
  have hKm_comp : ∀ m : Fin n, IsCompact (K m) := fun m ↦ (isCompact_and_nonempty_coord hK_orig m).1
  have : CompactSpace (PiSet K) := compactSpace_piSet hKm_comp
  have : ∀ m : Fin n, CompactSpace ↥(K m) := fun m ↦ isCompact_iff_compactSpace.mp (hKm_comp m)
  choose Λ hΛ_norm hΛ_eval using fun m : Fin n ↦
    exists_coord_markov_functional (isMarkovSet_coord hK_orig m) (gradedLexIndex hn i m)
  let polyToCMap : MvPolynomial (Fin n) ℂ →ₗ[ℂ] C(PiSet K, ℂ) :=
    { toFun := fun Q ↦ ⟨fun z ↦ eval z.1 Q,
      (continuous_eval_mvPolynomial Q).comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext z; simp
      map_smul' := fun _ _ ↦ by ext z; simp [smul_eq_mul] }
  have hpoly_basis : ∀ j : ℕ, polyToCMap (basisMonomial hn j) =
      prodCMap K (fun m ↦ monomCMap (K m) (gradedLexIndex hn j m)) := fun j ↦ by
    ext z; simp [polyToCMap, prodCMap, monomCMap, eval_basisMonomial, Fin.tupleMonomial_def]
  let Φ := productFunctional n K hKm_comp Λ
  have hΦ_lead :
      Φ (polyToCMap (basisMonomial hn i)) = (Fin.multiFactorial (gradedLexIndex hn i) : ℂ) := by
    rw [hpoly_basis i, productFunctional_prodCMap, Fin.multiFactorial_def, Nat.cast_prod]
    exact Finset.prod_congr rfl fun m _ ↦
      (hΛ_eval m (gradedLexIndex hn i m) (le_refl _)).trans (ite_eq_left rfl)
  have hΦ_lt : ∀ j : ℕ, j < i → Φ (polyToCMap (basisMonomial hn j)) = 0 := by
    intro j hj; rw [hpoly_basis j, productFunctional_prodCMap]
    obtain ⟨m₀, hm₀⟩ := exists_coord_lt_of_gradedLexLt ((gradedLexIndex_lt_iff hn).1 hj)
    exact Finset.prod_eq_zero (Finset.mem_univ m₀)
      (by rw [hΛ_eval m₀ (gradedLexIndex hn j m₀) (le_of_lt hm₀), ite_eq_right (ne_of_lt hm₀)])
  have hΦ_P : Φ (polyToCMap P) = (Fin.multiFactorial (gradedLexIndex hn i) : ℂ) := by
    rcases hP with ⟨c, rfl⟩; simp only [map_add, map_sum, ← smul_eq_C_mul, map_smul]
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [hΦ_lt j (Finset.mem_range.1 hj), smul_zero],
      add_zero, hΦ_lead]
  have hprod_norm : ∏ m : Fin n, ‖Λ m‖ ≤ M ^ Fin.multiDegree (gradedLexIndex hn i) *
      ((Fin.multiFactorial (gradedLexIndex hn i) : ℝ) ^ r) := by
    refine le_trans (finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ norm_nonneg _)
      fun m _ ↦ hΛ_norm m) ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum Finset.univ (gradedLexIndex hn i) M,
      Real.finsetProd_rpow Finset.univ (fun m ↦ ((gradedLexIndex hn i m).factorial : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) r]
    simp [Fin.multiDegree_def, Fin.multiFactorial_def]
  have hCMap_norm : ‖polyToCMap P‖ ≤ supNormOn (Set.univ.pi K) P :=
    (ContinuousMap.norm_le _ (supNormOn_nonneg hK_comp hK_ne _)).2 fun z ↦
      norm_eval_le_supNormOn hK_comp z.2 _
  rw [multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly hP, supNormOn_C hK_comp hK_ne, ← hΦ_P]
  exact le_trans (norm_productFunctional_le n K hKm_comp Λ (polyToCMap P))
    (le_trans (mul_le_mul_of_nonneg_left hCMap_norm (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      (mul_le_mul_of_nonneg_right hprod_norm (supNormOn_nonneg hK_comp hK_ne _)))

/-- **Remark 2** of `arXiv:2306.00216` (product case): if $K = \prod_j K_j \subset \mathbb{C}^n$
($n \ge 1$) is a Markov set of parameters $(M, r)$ and $P = \sum_{j=0}^i c_j e_j$, then
$\|D^{\alpha(i)} P\|_K \le M^{|\alpha(i)|} (\alpha(i)!)^r \|P\|_K$. -/
theorem IsMarkovSet.supNormOn_multiPDeriv_pi_le_of_sum_le {n : ℕ} (hn : 1 ≤ n)
    {K : Fin n → Set ℂ} {M r : ℝ} (hK : IsMarkovSet (Set.univ.pi K) M r)
    (i : ℕ) (c : ℕ → ℂ) :
    let P : MvPolynomial (Fin n) ℂ := ∑ j ∈ Finset.range (i + 1), C (c j) * basisMonomial hn j
    supNormOn (Set.univ.pi K)
        (MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P) ≤
      M ^ Fin.multiDegree (gradedLexIndex hn i) *
        ((Fin.multiFactorial (gradedLexIndex hn i) : ℝ) ^ r) *
        supNormOn (Set.univ.pi K) P := by
  intro P; have hK' := hK; rcases hK with ⟨hK_comp, hK_ne, hM, hr, _⟩
  by_cases hci : c i = 0
  · have hzero :
        MvPolynomial.multiPDeriv
            (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P = 0 := by
      dsimp only [P]; rw [Finset.sum_range_succ, hci, map_zero, zero_mul, add_zero, map_sum]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [← smul_eq_C_mul, map_smul, basisMonomial_def,
          multiPDeriv_monomial_eq_zero_of_gradedLexLt
            ((gradedLexIndex_lt_iff hn).1 (Finset.mem_range.1 hj)), smul_zero]
    rw [hzero, supNormOn_zero hK_ne]
    exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hM) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (supNormOn_nonneg hK_comp hK_ne P)
  · let Q : MvPolynomial (Fin n) ℂ :=
      basisMonomial hn i + ∑ j ∈ Finset.range i, C (c j / c i) * basisMonomial hn j
    have hQ : IsLeadingMonomialPoly hn i Q := ⟨fun j ↦ c j / c i, rfl⟩
    have hPQ : P = C (c i) * Q := by
      dsimp only [P, Q]; rw [Finset.sum_range_succ, add_comm, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hci]
    have hderiv :
        MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P =
          C (c i) *
            MvPolynomial.multiPDeriv
              (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) Q :=
      by rw [hPQ, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    rw [hderiv, hPQ, supNormOn_C_mul hK_comp hK_ne, supNormOn_C_mul hK_comp hK_ne]
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left (hK'.supNormOn_multiPDeriv_pi_le hn i hQ) (norm_nonneg _)

end HahnBanachProductBound

end Papers.arxiv_2306_00216
