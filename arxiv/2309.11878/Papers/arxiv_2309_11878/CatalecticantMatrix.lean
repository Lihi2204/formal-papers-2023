module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Zaare-Nahandi, "The image of the
   Veronese mapping is a determinantal variety; an elementary proof", arXiv:2309.11878 (v2),
   https://arxiv.org/abs/2309.11878v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.LinearAlgebra.Projectivization.Veronese

/-!
# Catalecticant Monomial and Coordinate Matrices of the Veronese Mapping

For $n \ge 0$ and $d \ge 1$, let $N = \binom{n+d}{n} - 1$. Ordering all monomials of degree $d$
in $x_0, \dots, x_n$ decreasingly by the lexicographic order induced by $x_0 > x_1 > \dots > x_n$
defines the Veronese mapping $\nu_d : \mathbb{P}^n \to \mathbb{P}^N$ together with the
$(n + 1) \times \binom{n+d-1}{n}$ monomial matrix $L$ and coordinate matrix $M$ whose $i$-th row
lists all degree-$d$ monomials divisible by $x_i$ (respectively, their corresponding projective
coordinates $z_{i_0,\dots,i_n}$) in decreasing lexicographic order.

## Main declarations

- `veroneseAmbientDim`, `veroneseAmbientDim_eq_choose`, `veroneseCatalecticantCols`,
  `veroneseCatalecticantCols_eq_choose`: dimensions $N + 1 = \binom{n+d}{n}$ and column count
  $\binom{n+d-1}{n}$.
- `veroneseDescExponentEquiv`, `veroneseDescExponent`, `veroneseDescExponent_strictAnti`:
  decreasing lexicographic enumeration of degree-$d$ exponent vectors.
- `veroneseDescMonomials`, `veroneseMap`, `veroneseMap_eq_map_rev_comp_veronese`,
  `veroneseMap_injective`: the degree-$d$ Veronese map in decreasing lexicographic coordinates.
- `veroneseEntryExponent`, `veroneseMatrixIndex`, `veroneseEntryExponent_strictAnti`,
  `exists_veroneseEntryExponent_eq_iff`, `purePowerCoordIndex`, `purePowerCol`: entry exponent
  indexing, row decreasingness, row exhaustiveness, and pure-power diagonal positions.
- `veroneseMonomialMatrix`, `veroneseCoordMatrix`, `veroneseEvalMatrix`: the matrices $L$, $M$,
  and specialized $M(z)$.
- `veroneseAmbientDim_two_three`, `veroneseCatalecticantCols_two_three`,
  `veroneseDescMonomials_two_three`, `veroneseMonomialMatrix_two_three`,
  `veroneseCoordMatrix_two_three`: verification of the $(n, d) = (2, 3)$ example.

## Source correspondence

- `main.tex` (`arXiv:2309.11878v2`), Section 1 (Veronese mapping
  $\nu_d$) and Section 2 (Construction and Example).
-/

public section

open Finset MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2309_11878

/-! ### Dimensions and decreasing lexicographic exponent enumeration -/

/-- The number $N + 1 = \binom{n+d}{n}$ of monomials of degree $d$ in $n + 1$ variables. -/
@[expose] def veroneseAmbientDim (n d : ℕ) : ℕ :=
  TauCeti.veroneseDim (n + 1) d

/-- Unfolding equation for `veroneseAmbientDim`. -/
theorem veroneseAmbientDim_def (n d : ℕ) :
    veroneseAmbientDim n d = TauCeti.veroneseDim (n + 1) d := rfl

private lemma sum_range_choose_add (n d : ℕ) :
    ∑ m ∈ range (d + 1), Nat.choose (n + m) n = Nat.choose (n + 1 + d) (n + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    have hch : Nat.choose (n + 1 + d + 1) (n + 1) =
        Nat.choose (n + 1 + d) n + Nat.choose (n + 1 + d) (n + 1) :=
      Nat.choose_succ_succ (n + 1 + d) n
    have hassoc1 : n + (d + 1) = n + 1 + d := by omega
    have hassoc2 : n + 1 + (d + 1) = n + 1 + d + 1 := by omega
    rw [hassoc1, hassoc2, hch, add_comm]

private lemma card_antidiagonalTuple_succ_eq_choose :
    ∀ (n d : ℕ), (Nat.antidiagonalTuple (n + 1) d).card = Nat.choose (n + d) n
  | 0, d => by simp
  | n + 1, d => by
    have hbij :
        (Nat.antidiagonalTuple (n + 2) d).card =
          ∑ k ∈ range (d + 1), (Nat.antidiagonalTuple (n + 1) (d - k)).card := by
      rw [← card_sigma]
      refine Finset.card_bij
        (fun α _ ↦ (⟨α 0, Fin.tail α⟩ : Σ _ : ℕ, Fin (n + 1) → ℕ))
        (fun α hα ↦ ?_) (fun α₁ _ α₂ _ h ↦ ?_) (fun p hp ↦ ?_)
      · rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hα
        rw [mem_sigma, mem_range, Nat.mem_antidiagonalTuple]
        dsimp only [Fin.tail]
        exact ⟨by omega, by omega⟩
      · have h0 : α₁ 0 = α₂ 0 := congrArg Sigma.fst h
        have htail : Fin.tail α₁ = Fin.tail α₂ := eq_of_heq (Sigma.ext_iff.mp h).2
        ext i
        refine Fin.cases h0 (fun j ↦ congrFun htail j) i
      · rcases p with ⟨k, β⟩
        rw [mem_sigma, mem_range, Nat.mem_antidiagonalTuple] at hp
        dsimp only at hp
        refine ⟨Fin.cons k β, Nat.mem_antidiagonalTuple.mpr ?_, ?_⟩
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          omega
        · simp [Fin.tail_cons]
    rw [hbij]
    simp_rw [card_antidiagonalTuple_succ_eq_choose n]
    have hrev :
        ∑ k ∈ range (d + 1), Nat.choose (n + (d - k)) n =
          ∑ m ∈ range (d + 1), Nat.choose (n + m) n := by
      refine sum_bij (fun k _ ↦ d - k) (fun k hk ↦ mem_range.mpr (by rw [mem_range] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [mem_range] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨d - m, mem_range.mpr (by rw [mem_range] at hm; omega),
          by rw [mem_range] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrev]
    simpa only [Nat.add_right_comm n 1 d] using sum_range_choose_add n d

private lemma veroneseDim_eq_card_antidiagonalTuple (N d : ℕ) :
    TauCeti.veroneseDim N d = (Nat.antidiagonalTuple N d).card := by
  have heq := Fintype.card_congr ((TauCeti.veroneseExponentEquiv N d).trans
    { toFun := fun α ↦ (⟨α.1, Nat.mem_antidiagonalTuple.mpr α.2⟩ :
        ↥(Nat.antidiagonalTuple N d))
      invFun := fun α ↦ ⟨α.1, Nat.mem_antidiagonalTuple.mp α.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
  simpa only [Fintype.card_fin, Fintype.card_coe] using heq

/-- `veroneseAmbientDim n d` equals $\binom{n+d}{n}$. -/
theorem veroneseAmbientDim_eq_choose (n d : ℕ) :
    veroneseAmbientDim n d = Nat.choose (n + d) n := by
  rw [veroneseAmbientDim_def, veroneseDim_eq_card_antidiagonalTuple,
    card_antidiagonalTuple_succ_eq_choose]

/-- `veroneseAmbientDim n d` is positive for all `n` and `d`. -/
instance instNeZeroVeroneseAmbientDim (n d : ℕ) : NeZero (veroneseAmbientDim n d) :=
  TauCeti.instNeZeroVeroneseDim d

/-- The number $\binom{n + (d - 1)}{n}$ of columns of the matrices $L$ and $M$ (equal to
$\binom{n+d-1}{n}$ when $d \ne 0$). -/
@[expose] def veroneseCatalecticantCols (n d : ℕ) : ℕ :=
  TauCeti.veroneseDim (n + 1) (d - 1)

/-- Unfolding equation for `veroneseCatalecticantCols`. -/
theorem veroneseCatalecticantCols_def (n d : ℕ) :
    veroneseCatalecticantCols n d = TauCeti.veroneseDim (n + 1) (d - 1) := rfl

/-- `veroneseCatalecticantCols n d` equals $\binom{n + (d - 1)}{n}$ for all `n` and `d`. -/
theorem veroneseCatalecticantCols_eq_choose_pred (n d : ℕ) :
    veroneseCatalecticantCols n d = Nat.choose (n + (d - 1)) n := by
  rw [veroneseCatalecticantCols_def, veroneseDim_eq_card_antidiagonalTuple,
    card_antidiagonalTuple_succ_eq_choose]

/-- For positive degree `[NeZero d]`, `veroneseCatalecticantCols n d` equals $\binom{n+d-1}{n}$. -/
theorem veroneseCatalecticantCols_eq_choose (n d : ℕ) [NeZero d] :
    veroneseCatalecticantCols n d = Nat.choose (n + d - 1) n := by
  rw [veroneseCatalecticantCols_eq_choose_pred, Nat.add_sub_assoc (NeZero.pos d)]

/-- `veroneseCatalecticantCols n d` is positive for all `n` and `d`. -/
instance instNeZeroVeroneseCatalecticantCols (n d : ℕ) :
    NeZero (veroneseCatalecticantCols n d) :=
  TauCeti.instNeZeroVeroneseDim (d - 1)

/-- Equivalence indexing degree-$d$ exponent vectors in $n + 1$ variables in **decreasing**
lexicographic order induced by $x_0 > x_1 > \dots > x_n$. -/
noncomputable def veroneseDescExponentEquiv (n d : ℕ) :
    Fin (veroneseAmbientDim n d) ≃ {α : Fin (n + 1) → ℕ // ∑ i, α i = d} :=
  Fin.revPerm.trans (TauCeti.veroneseExponentEquiv (n + 1) d)

/-- The $k$-th degree-$d$ exponent vector $(i_0, \dots, i_n)$ in decreasing lexicographic order. -/
noncomputable def veroneseDescExponent (n d : ℕ) (k : Fin (veroneseAmbientDim n d)) :
    Fin (n + 1) → ℕ :=
  (veroneseDescExponentEquiv n d k).1

/-- Characterization of `veroneseDescExponent` in terms of `TauCeti.veroneseExponent`. -/
theorem veroneseDescExponent_def (n d : ℕ) (k : Fin (veroneseAmbientDim n d)) :
    veroneseDescExponent n d k = TauCeti.veroneseExponent (n + 1) d (Fin.rev k) :=
  TauCeti.veroneseExponentEquiv_apply (Fin.rev k)

/-- Every enumerated exponent vector has total degree $d$. -/
@[simp]
theorem sum_veroneseDescExponent {n : ℕ} (d : ℕ) (k : Fin (veroneseAmbientDim n d)) :
    ∑ i, veroneseDescExponent n d k i = d :=
  (veroneseDescExponentEquiv n d k).2

/-- Distinct indices enumerate distinct degree-$d$ exponent vectors. -/
theorem veroneseDescExponent_injective {n : ℕ} (d : ℕ) :
    Function.Injective (veroneseDescExponent n d) :=
  Subtype.val_injective.comp (veroneseDescExponentEquiv n d).injective

/-- Recovering the exponent vector from `(veroneseDescExponentEquiv n d).symm`. -/
@[simp]
theorem veroneseDescExponent_veroneseDescExponentEquiv_symm {n d : ℕ}
    (α : {α : Fin (n + 1) → ℕ // ∑ i, α i = d}) :
    veroneseDescExponent n d ((veroneseDescExponentEquiv n d).symm α) = α := by
  rw [veroneseDescExponent, Equiv.apply_symm_apply]

/-- The enumeration `veroneseDescExponent n d` is strictly decreasing in lexicographic order. -/
theorem veroneseDescExponent_strictAnti (n d : ℕ) :
    StrictAnti fun k ↦ toLex (veroneseDescExponent n d k) := by
  intro a b hab
  dsimp only
  rw [veroneseDescExponent_def, veroneseDescExponent_def]
  exact TauCeti.veroneseExponent_strictMono (n + 1) d (Fin.rev_lt_rev.mpr hab)

/-! ### Veronese mapping $\nu_d : \mathbb{P}^n \to \mathbb{P}^N$ in decreasing lex order -/

section VeroneseMap

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The vector of degree-$d$ monomials $\prod_{r=0}^n x_r^{\alpha_r}$ ordered decreasingly by the
lexicographic order $x_0 > x_1 > \dots > x_n$. -/
noncomputable def veroneseDescMonomials (d : ℕ) (x : Fin (n + 1) → K) :
    Fin (veroneseAmbientDim n d) → K :=
  fun k ↦ ∏ r, x r ^ veroneseDescExponent n d k r

/-- Unfolding equation for `veroneseDescMonomials`. -/
theorem veroneseDescMonomials_def (d : ℕ) (x : Fin (n + 1) → K) :
    veroneseDescMonomials d x = fun k ↦ ∏ r, x r ^ veroneseDescExponent n d k r := by
  rfl

/-- Evaluation of `veroneseDescMonomials` at index `k`. -/
@[simp]
theorem veroneseDescMonomials_apply (d : ℕ) (x : Fin (n + 1) → K)
    (k : Fin (veroneseAmbientDim n d)) :
    veroneseDescMonomials d x k = ∏ r, x r ^ veroneseDescExponent n d k r := by
  rfl

/-- `veroneseDescMonomials d x` equals `TauCeti.veroneseMonomials d x` composed with `Fin.rev`. -/
theorem veroneseDescMonomials_eq_veroneseMonomials_rev (d : ℕ) (x : Fin (n + 1) → K)
    (k : Fin (veroneseAmbientDim n d)) :
    veroneseDescMonomials d x k = TauCeti.veroneseMonomials d x (Fin.rev k) := by
  rw [veroneseDescMonomials_apply, TauCeti.veroneseMonomials_apply, veroneseDescExponent_def]

/-- `veroneseDescMonomials d` is homogeneous of degree $d$. -/
theorem veroneseDescMonomials_smul (d : ℕ) (c : K) (x : Fin (n + 1) → K) :
    veroneseDescMonomials d (c • x) = c ^ d • veroneseDescMonomials d x := by
  ext k
  rw [Pi.smul_apply, veroneseDescMonomials_eq_veroneseMonomials_rev,
    veroneseDescMonomials_eq_veroneseMonomials_rev, TauCeti.veroneseMonomials_smul, Pi.smul_apply]

/-- For a nonzero vector `x`, `veroneseDescMonomials d x` is nonzero. -/
theorem veroneseDescMonomials_ne_zero [NoZeroDivisors K] (d : ℕ) {x : Fin (n + 1) → K}
    (hx : x ≠ 0) : veroneseDescMonomials d x ≠ 0 := by
  intro h0
  apply TauCeti.veroneseMonomials_ne_zero d hx
  ext k
  have hk : veroneseDescMonomials d x (Fin.rev (k : Fin (veroneseAmbientDim n d))) = 0 :=
    congrFun h0 (Fin.rev (k : Fin (veroneseAmbientDim n d)))
  rw [veroneseDescMonomials_eq_veroneseMonomials_rev] at hk
  change TauCeti.veroneseMonomials d x k.rev.rev = 0 at hk
  rwa [Fin.rev_rev] at hk

end VeroneseMap

section VeroneseField

variable (K : Type*) [Field K] (n d : ℕ)

/-- The **Veronese mapping** $\nu_d : \mathbb{P}^n \to \mathbb{P}^N$ of degree $d$, sending
$[x_0 : \dots : x_n]$ to $[x_0^d : x_0^{d-1} x_1 : \dots : x_n^d]$ in decreasing lexicographic
order. -/
noncomputable def veroneseMap :
    ℙ K (Fin (n + 1) → K) → ℙ K (Fin (veroneseAmbientDim n d) → K) :=
  Projectivization.lift
    (fun x ↦ Projectivization.mk K (veroneseDescMonomials d x.1)
      (veroneseDescMonomials_ne_zero d x.2))
    (by
      rintro ⟨-, ha⟩ ⟨w, hw⟩ t rfl
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        ⟨t ^ d, (veroneseDescMonomials_smul d t w).symm⟩)

/-- Unfolding equation for `veroneseMap`. -/
theorem veroneseMap_def :
    veroneseMap K n d =
      Projectivization.lift
        (fun x ↦ Projectivization.mk K (veroneseDescMonomials d x.1)
          (veroneseDescMonomials_ne_zero d x.2))
        (by
          rintro ⟨-, ha⟩ ⟨w, hw⟩ t rfl
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
            ⟨t ^ d, (veroneseDescMonomials_smul d t w).symm⟩) := by
  rfl

/-- Evaluation of `veroneseMap` on homogeneous coordinates `[x]`. -/
@[simp]
theorem veroneseMap_mk (x : Fin (n + 1) → K) (hx : x ≠ 0) :
    veroneseMap K n d (Projectivization.mk K x hx) =
      Projectivization.mk K (veroneseDescMonomials d x) (veroneseDescMonomials_ne_zero d hx) := by
  rfl

/-- `veroneseMap K n d` agrees with `Projectivization.veronese K d` composed with coordinate
reversal `Fin.revPerm`. -/
theorem veroneseMap_eq_map_rev_comp_veronese :
    veroneseMap K n d =
      Projectivization.map (LinearEquiv.funCongrLeft K K Fin.revPerm).toLinearMap
        (LinearEquiv.injective _) ∘ Projectivization.veronese K d := by
  ext p
  induction p using Projectivization.ind with | h x hx =>
  simp only [Function.comp_apply, veroneseMap_mk, Projectivization.veronese_mk,
    Projectivization.map_mk]
  congr 1
  ext k
  rw [veroneseDescMonomials_eq_veroneseMonomials_rev]
  change TauCeti.veroneseMonomials d x (Fin.rev k) =
    LinearEquiv.funCongrLeft K K Fin.revPerm (TauCeti.veroneseMonomials d x)
      (k : Fin (TauCeti.veroneseDim (n + 1) d))
  rw [LinearEquiv.funCongrLeft_apply]
  rfl

/-- For `d ≠ 0`, `veroneseMap K n d` is injective. -/
theorem veroneseMap_injective {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (veroneseMap K n d) := by
  rw [veroneseMap_eq_map_rev_comp_veronese]
  exact (Projectivization.map_injective _ (LinearEquiv.injective _)).comp
    (Projectivization.veronese_injective hd)

end VeroneseField

/-! ### Indexing of rows and columns of the matrices $L$ and $M$ -/

/-- The $c$-th exponent vector of total degree `d - 1` (truncated in $\mathbb{N}$ at $d = 0$) in
decreasing lexicographic order, indexing column $c$ of $L$ and $M$ when $d \ne 0$. -/
noncomputable def veroneseColExponent (n d : ℕ) (c : Fin (veroneseCatalecticantCols n d)) :
    Fin (n + 1) → ℕ :=
  veroneseDescExponent n (d - 1) c

/-- Unfolding equation for `veroneseColExponent`. -/
theorem veroneseColExponent_def (n d : ℕ) (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseColExponent n d c = veroneseDescExponent n (d - 1) c := by
  rfl

/-- Sum of entries of `veroneseColExponent n d c` is `d - 1`. -/
@[simp]
theorem sum_veroneseColExponent (n d : ℕ) (c : Fin (veroneseCatalecticantCols n d)) :
    ∑ r, veroneseColExponent n d c r = d - 1 :=
  sum_veroneseDescExponent (d - 1) c

/-- The exponent vector $e_i + \beta^{(c)}$ of entry $(i, c)$ of the matrices $L$ and $M$, where
$\beta^{(c)}$ is the $c$-th degree-$(d - 1)$ exponent vector (having total degree $d$ whenever
$d \ne 0$). -/
noncomputable def veroneseEntryExponent (n d : ℕ) (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) : Fin (n + 1) → ℕ :=
  Pi.single i 1 + veroneseColExponent n d c

/-- Unfolding equation for `veroneseEntryExponent`. -/
theorem veroneseEntryExponent_def (n d : ℕ) (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseEntryExponent n d i c = Pi.single i 1 + veroneseColExponent n d c := by
  rfl

/-- For `[NeZero d]`, every entry exponent vector of $L$ and $M$ has total degree $d$. -/
@[simp]
theorem sum_veroneseEntryExponent (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) :
    ∑ r, veroneseEntryExponent n d i c r = d := by
  simp only [veroneseEntryExponent_def, Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single',
    sum_veroneseColExponent]
  exact Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))

/-- The coordinate index in $\mathbb{P}^N$ of entry $(i, c)$ of $M$. -/
noncomputable def veroneseMatrixIndex (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) : Fin (veroneseAmbientDim n d) :=
  (veroneseDescExponentEquiv n d).symm
    ⟨veroneseEntryExponent n d i c, sum_veroneseEntryExponent n d i c⟩

/-- The exponent vector at `veroneseMatrixIndex n d i c` is `veroneseEntryExponent n d i c`. -/
@[simp]
theorem veroneseDescExponent_veroneseMatrixIndex (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseDescExponent n d (veroneseMatrixIndex n d i c) = veroneseEntryExponent n d i c :=
  veroneseDescExponent_veroneseDescExponentEquiv_symm _

private lemma toLex_lt_iff {m : ℕ} (x y : Fin m → ℕ) :
    toLex x < toLex y ↔ ∃ k, (∀ j < k, x j = y j) ∧ x k < y k :=
  Iff.rfl

private lemma toLex_add_single_lt_iff {m : ℕ} (i : Fin m) (α β : Fin m → ℕ) :
    toLex (Pi.single i 1 + α) < toLex (Pi.single i 1 + β) ↔ toLex α < toLex β := by
  simp only [toLex_lt_iff, Pi.add_apply]
  constructor
  · rintro ⟨k, heq, hlt⟩
    refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · have hj_eq := heq j hj
      by_cases hji : j = i
      · subst hji; simp at hj_eq; omega
      · simpa [Pi.single_eq_of_ne hji] using hj_eq
    · by_cases hki : k = i
      · subst hki; simp at hlt; omega
      · simpa [Pi.single_eq_of_ne hki] using hlt
  · rintro ⟨k, heq, hlt⟩
    refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · have hj_eq := heq j hj
      by_cases hji : j = i
      · subst hji; simp; omega
      · simpa [Pi.single_eq_of_ne hji] using hj_eq
    · by_cases hki : k = i
      · subst hki; simp; omega
      · simpa [Pi.single_eq_of_ne hki] using hlt

/-- Along every row $i$, the exponent vectors `veroneseEntryExponent n d i c` appear in strictly
decreasing lexicographic order. -/
theorem veroneseEntryExponent_strictAnti (n d : ℕ) (i : Fin (n + 1)) :
    StrictAnti fun c ↦ toLex (veroneseEntryExponent n d i c) := by
  intro c₁ c₂ hc
  dsimp only
  rw [veroneseEntryExponent_def, veroneseEntryExponent_def]
  exact (toLex_add_single_lt_iff i _ _).mpr (veroneseDescExponent_strictAnti n (d - 1) hc)

/-- Along every row $i$, the coordinate indices `veroneseMatrixIndex n d i c` are strictly
increasing with the column index `c`. -/
theorem veroneseMatrixIndex_strictMono (n d : ℕ) [NeZero d] (i : Fin (n + 1)) :
    StrictMono (veroneseMatrixIndex n d i) := by
  intro c₁ c₂ hc
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 := congrArg (fun idx ↦ toLex (veroneseDescExponent n d idx)) heq
    simp only [veroneseDescExponent_veroneseMatrixIndex] at h1
    exact (veroneseEntryExponent_strictAnti n d i hc).ne h1
  · have h1 := veroneseDescExponent_strictAnti n d hlt
    simp only [veroneseDescExponent_veroneseMatrixIndex] at h1
    exact lt_asymm h1 (veroneseEntryExponent_strictAnti n d i hc)

/-- Row $i$ of $L$ and $M$ (i.e., `veroneseEntryExponent n d i`) hits precisely the exponent
vectors $\alpha$ of sum $d$ having $1 \le \alpha_i$ (monomials divisible by $x_i$). -/
theorem exists_veroneseEntryExponent_eq_iff (n d : ℕ) (i : Fin (n + 1))
    {α : Fin (n + 1) → ℕ} (hα : ∑ r, α r = d) :
    (∃ c : Fin (veroneseCatalecticantCols n d), veroneseEntryExponent n d i c = α) ↔ 1 ≤ α i := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [veroneseEntryExponent_def]
  · intro hi
    let β : Fin (n + 1) → ℕ := fun r ↦ if r = i then α r - 1 else α r
    have hβ_sum : ∑ r, β r = d - 1 := by
      have h1 : ∑ r, α r = α i + ∑ r ∈ univ.erase i, α r :=
        (add_sum_erase univ α (mem_univ i)).symm
      have h2 : ∑ r, β r = β i + ∑ r ∈ univ.erase i, β r :=
        (add_sum_erase univ β (mem_univ i)).symm
      have herase : ∑ r ∈ univ.erase i, β r = ∑ r ∈ univ.erase i, α r :=
        sum_congr rfl fun r hr ↦ by simp [β, (mem_erase.mp hr).1]
      rw [h2, herase]
      simp only [β, ↓reduceIte]
      omega
    let c₀ : Fin (veroneseCatalecticantCols n d) :=
      (veroneseDescExponentEquiv n (d - 1)).symm ⟨β, hβ_sum⟩
    refine ⟨c₀, ?_⟩
    rw [veroneseEntryExponent_def, veroneseColExponent_def,
      veroneseDescExponent_veroneseDescExponentEquiv_symm]
    ext r
    by_cases hri : r = i
    · subst hri; simp [β]; omega
    · simp [β, hri]

/-- The coordinate index in $\mathbb{P}^N$ corresponding to the pure power $x_i^d$. -/
noncomputable def purePowerCoordIndex (n d : ℕ) (i : Fin (n + 1)) : Fin (veroneseAmbientDim n d) :=
  (veroneseDescExponentEquiv n d).symm ⟨Pi.single i d, Fintype.sum_pi_single' i d⟩

/-- The exponent vector at `purePowerCoordIndex n d i` is $d e_i$. -/
@[simp]
theorem veroneseDescExponent_purePowerCoordIndex (n d : ℕ) (i : Fin (n + 1)) :
    veroneseDescExponent n d (purePowerCoordIndex n d i) = Pi.single i d :=
  veroneseDescExponent_veroneseDescExponentEquiv_symm _

/-- The column index corresponding to $(d - 1) e_i$ (truncated in $\mathbb{N}$ at $d = 0$), which
places $x_i^d$ and $z_{d e_i}$ in row $i$ of $L$ and $M$ whenever $d \ne 0$. -/
noncomputable def purePowerCol (n d : ℕ) (i : Fin (n + 1)) :
    Fin (veroneseCatalecticantCols n d) :=
  (veroneseDescExponentEquiv n (d - 1)).symm ⟨Pi.single i (d - 1), Fintype.sum_pi_single' i (d - 1)⟩

/-- The degree-$(d - 1)$ exponent vector of `purePowerCol n d i` is $(d - 1) e_i$. -/
@[simp]
theorem veroneseColExponent_purePowerCol (n d : ℕ) (i : Fin (n + 1)) :
    veroneseColExponent n d (purePowerCol n d i) = Pi.single i (d - 1) :=
  veroneseDescExponent_veroneseDescExponentEquiv_symm _

/-- In row $i$ and column `purePowerCol n d i`, the matrix $M$ holds $z_{d e_i}$. -/
@[simp]
theorem veroneseMatrixIndex_purePowerCol (n d : ℕ) [NeZero d] (i : Fin (n + 1)) :
    veroneseMatrixIndex n d i (purePowerCol n d i) = purePowerCoordIndex n d i := by
  apply veroneseDescExponent_injective d
  rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_def,
    veroneseColExponent_purePowerCol, veroneseDescExponent_purePowerCoordIndex, ← Pi.single_add]
  congr 1
  exact Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))

/-- In row $r$ and column `purePowerCol n d i`, the entry exponent vector is $(d - 1) e_i + e_r$. -/
@[simp]
theorem veroneseEntryExponent_purePowerCol (n d : ℕ) (r i : Fin (n + 1)) :
    veroneseEntryExponent n d r (purePowerCol n d i) = Pi.single i (d - 1) + Pi.single r 1 := by
  rw [veroneseEntryExponent_def, veroneseColExponent_purePowerCol,
    add_comm (Pi.single r 1)]

/-! ### Construction of the matrices $L$ and $M$ -/

section Matrices

variable (R : Type*) [CommSemiring R]

/-- The $(n + 1) \times \binom{n+d-1}{n}$ monomial matrix $L$ over $R[x_0, \dots, x_n]$ whose
$(i, c)$-entry is the $c$-th degree-$d$ monomial divisible by $x_i$ in decreasing lexicographic
order. -/
noncomputable def veroneseMonomialMatrix (n d : ℕ) [NeZero d] :
    Matrix (Fin (n + 1)) (Fin (veroneseCatalecticantCols n d)) (MvPolynomial (Fin (n + 1)) R) :=
  Matrix.of fun i c ↦
    ∏ r : Fin (n + 1), X r ^ veroneseDescExponent n d (veroneseMatrixIndex n d i c) r

/-- Entry formula for `veroneseMonomialMatrix`. -/
@[simp]
theorem veroneseMonomialMatrix_apply (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseMonomialMatrix R n d i c =
      ∏ r : Fin (n + 1), X r ^ veroneseEntryExponent n d i c r := by
  simp [veroneseMonomialMatrix]

/-- Evaluating the $(i, c)$-entry of $L$ at $x = (x_0, \dots, x_n)$ yields
$x_i \prod_{r=0}^n x_r^{\beta^{(c)}_r}$. -/
theorem eval_veroneseMonomialMatrix_apply (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) (x : Fin (n + 1) → R) :
    eval x (veroneseMonomialMatrix R n d i c) =
      x i * ∏ r : Fin (n + 1), x r ^ veroneseColExponent n d c r := by
  rw [veroneseMonomialMatrix_apply, map_prod]
  simp only [veroneseEntryExponent_def, Pi.add_apply, pow_add, map_mul, map_pow, eval_X,
    prod_mul_distrib, Fintype.prod_pow_pi_single, pow_one]

/-- The $(n + 1) \times \binom{n+d-1}{n}$ coordinate matrix $M$ over
$R[z_{i_0,\dots,i_n} : i_0 + \dots + i_n = d]$, obtained from $L$ by replacing each monomial
$x_0^{i_0} \cdots x_n^{i_n}$ with the projective coordinate indeterminate $z_{i_0,\dots,i_n}$. -/
noncomputable def veroneseCoordMatrix (n d : ℕ) [NeZero d] :
    Matrix (Fin (n + 1)) (Fin (veroneseCatalecticantCols n d))
      (MvPolynomial (Fin (veroneseAmbientDim n d)) R) :=
  Matrix.of fun i c ↦ X (veroneseMatrixIndex n d i c)

/-- Entry formula for `veroneseCoordMatrix`. -/
@[simp]
theorem veroneseCoordMatrix_apply (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseCoordMatrix R n d i c = X (veroneseMatrixIndex n d i c) := by
  rfl

/-- Evaluating $M$ at the degree-$d$ monomials of $x$ recovers the evaluation of $L$ at $x$. -/
theorem eval_veroneseDescMonomials_veroneseCoordMatrix (n d : ℕ) [NeZero d] (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) (x : Fin (n + 1) → R) :
    eval (veroneseDescMonomials d x) (veroneseCoordMatrix R n d i c) =
      eval x (veroneseMonomialMatrix R n d i c) := by
  simp [veroneseCoordMatrix_apply, veroneseMonomialMatrix_apply]

end Matrices

/-- The specialized $(n + 1) \times \binom{n+d-1}{n}$ matrix $M(z)$ evaluated at a coordinate
vector $z : \mathrm{Fin}(\mathrm{veroneseAmbientDim}\ n\ d) \to K$. -/
noncomputable def veroneseEvalMatrix {K : Type*} (n d : ℕ) [NeZero d]
    (z : Fin (veroneseAmbientDim n d) → K) :
    Matrix (Fin (n + 1)) (Fin (veroneseCatalecticantCols n d)) K :=
  Matrix.of fun i c ↦ z (veroneseMatrixIndex n d i c)

/-- Entry formula for `veroneseEvalMatrix`. -/
@[simp]
theorem veroneseEvalMatrix_apply {K : Type*} (n d : ℕ) [NeZero d]
    (z : Fin (veroneseAmbientDim n d) → K) (i : Fin (n + 1))
    (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseEvalMatrix n d z i c = z (veroneseMatrixIndex n d i c) := by
  rfl

/-- Specializing $M$ at `veroneseDescMonomials d x` produces the matrix $L(x)$. -/
theorem veroneseEvalMatrix_veroneseDescMonomials {K : Type*} [CommSemiring K] (n d : ℕ) [NeZero d]
    (x : Fin (n + 1) → K) (i : Fin (n + 1)) (c : Fin (veroneseCatalecticantCols n d)) :
    veroneseEvalMatrix n d (veroneseDescMonomials d x) i c =
      x i * ∏ r : Fin (n + 1), x r ^ veroneseColExponent n d c r := by
  rw [veroneseEvalMatrix_apply, veroneseDescMonomials_apply,
    veroneseDescExponent_veroneseMatrixIndex]
  simp only [veroneseEntryExponent_def, Pi.add_apply, pow_add, prod_mul_distrib,
    Fintype.prod_pow_pi_single, pow_one]

/-! ### Worked example: $\nu_3 : \mathbb{P}^2 \to \mathbb{P}^9$ -/

/-- For $n = 2, d = 3$, the ambient dimension is $N + 1 = 10$ ($N = 9$). -/
theorem veroneseAmbientDim_two_three : veroneseAmbientDim 2 3 = 10 := by
  rw [veroneseAmbientDim_eq_choose]
  decide

/-- For $n = 2, d = 3$, the matrices $L$ and $M$ have $\binom{4}{2} = 6$ columns. -/
theorem veroneseCatalecticantCols_two_three : veroneseCatalecticantCols 2 3 = 6 := by
  rw [veroneseCatalecticantCols_eq_choose]
  decide

private noncomputable def idxTwoThree (a b c : ℕ) (h : a + b + c = 3) :
    Fin (veroneseAmbientDim 2 3) :=
  (veroneseDescExponentEquiv 2 3).symm ⟨![a, b, c], by simp [Fin.sum_univ_three]; omega⟩

private lemma veroneseDescExponent_idxTwoThree (a b c : ℕ) (h : a + b + c = 3) :
    veroneseDescExponent 2 3 (idxTwoThree a b c h) = ![a, b, c] :=
  veroneseDescExponent_veroneseDescExponentEquiv_symm _

private lemma idxTwoThree_lt {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (h₁ : a₁ + b₁ + c₁ = 3)
    (h₂ : a₂ + b₂ + c₂ = 3) (hlt : toLex ![a₂, b₂, c₂] < toLex ![a₁, b₁, c₁]) :
    idxTwoThree a₁ b₁ c₁ h₁ < idxTwoThree a₂ b₂ c₂ h₂ := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · have h := congrArg (fun k ↦ toLex (veroneseDescExponent 2 3 k)) heq
    simp only [veroneseDescExponent_idxTwoThree] at h
    exact hlt.ne h
  · have h := veroneseDescExponent_strictAnti 2 3 hlt'
    simp only [veroneseDescExponent_idxTwoThree] at h
    exact lt_asymm h hlt

private lemma eq_fin10_of_strictMono {f : Fin 10 → Fin (veroneseAmbientDim 2 3)}
    (hf : StrictMono f) :
    ∀ k : Fin 10, f k = finCongr veroneseAmbientDim_two_three.symm k := by
  let g : Fin 10 → Fin 10 := fun k ↦ finCongr veroneseAmbientDim_two_three (f k)
  have hg : StrictMono g := fun i j hij ↦ by
    change (f i).1 < (f j).1
    exact hf hij
  have hg_id : ∀ k : Fin 10, g k = k := by
    have h : ∀ (d : ℕ) (k : Fin 10), 9 - k.1 = d → g k = k := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro k hk
        refine le_antisymm ?_ (hg.id_le k)
        by_contra! hlt
        have hgg : g (g k) = g k := ih (9 - (g k).1) (by omega) (g k) rfl
        exact hlt.ne (hg.injective hgg).symm
    exact fun k ↦ h (9 - k.1) k rfl
  intro k
  have h := congrArg (finCongr veroneseAmbientDim_two_three.symm) (hg_id k)
  simpa [g] using h

private lemma veroneseDescExponent_two_three_list :
    let e : Fin 10 → Fin (veroneseAmbientDim 2 3) := finCongr veroneseAmbientDim_two_three.symm
    (veroneseDescExponent 2 3 (e 0) = ![3, 0, 0]) ∧
    (veroneseDescExponent 2 3 (e 1) = ![2, 1, 0]) ∧
    (veroneseDescExponent 2 3 (e 2) = ![2, 0, 1]) ∧
    (veroneseDescExponent 2 3 (e 3) = ![1, 2, 0]) ∧
    (veroneseDescExponent 2 3 (e 4) = ![1, 1, 1]) ∧
    (veroneseDescExponent 2 3 (e 5) = ![1, 0, 2]) ∧
    (veroneseDescExponent 2 3 (e 6) = ![0, 3, 0]) ∧
    (veroneseDescExponent 2 3 (e 7) = ![0, 2, 1]) ∧
    (veroneseDescExponent 2 3 (e 8) = ![0, 1, 2]) ∧
    (veroneseDescExponent 2 3 (e 9) = ![0, 0, 3]) := by
  let f : Fin 10 → Fin (veroneseAmbientDim 2 3) :=
    ![idxTwoThree 3 0 0 rfl, idxTwoThree 2 1 0 rfl, idxTwoThree 2 0 1 rfl,
      idxTwoThree 1 2 0 rfl, idxTwoThree 1 1 1 rfl, idxTwoThree 1 0 2 rfl,
      idxTwoThree 0 3 0 rfl, idxTwoThree 0 2 1 rfl, idxTwoThree 0 1 2 rfl,
      idxTwoThree 0 0 3 rfl]
  have hf_succ : ∀ i : Fin 9, f i.castSucc < f i.succ := by
    intro i
    fin_cases i <;> apply idxTwoThree_lt rfl rfl
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
  have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr hf_succ
  have heq := eq_fin10_of_strictMono hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := heq 0; simp only [f, Matrix.cons_val_zero] at h
    rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 1; simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 2; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 3; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 4; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 5; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 6; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 7; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 8; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]
  · have h := heq 9; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseDescExponent_idxTwoThree]

/-- Explicit coordinates of $\nu_3([x_0 : x_1 : x_2])$ in $\mathbb{P}^9$, matching the worked
example $[x_0^3 : x_0^2 x_1 : x_0^2 x_2 : x_0 x_1^2 : x_0 x_1 x_2 : x_0 x_2^2 : x_1^3 :
x_1^2 x_2 : x_1 x_2^2 : x_2^3]$. -/
theorem veroneseDescMonomials_two_three {K : Type*} [CommRing K] (x : Fin 3 → K) :
    let e : Fin 10 → Fin (veroneseAmbientDim 2 3) := finCongr veroneseAmbientDim_two_three.symm
    (veroneseDescMonomials 3 x (e 0) = x 0 ^ 3) ∧
    (veroneseDescMonomials 3 x (e 1) = x 0 ^ 2 * x 1) ∧
    (veroneseDescMonomials 3 x (e 2) = x 0 ^ 2 * x 2) ∧
    (veroneseDescMonomials 3 x (e 3) = x 0 * x 1 ^ 2) ∧
    (veroneseDescMonomials 3 x (e 4) = x 0 * x 1 * x 2) ∧
    (veroneseDescMonomials 3 x (e 5) = x 0 * x 2 ^ 2) ∧
    (veroneseDescMonomials 3 x (e 6) = x 1 ^ 3) ∧
    (veroneseDescMonomials 3 x (e 7) = x 1 ^ 2 * x 2) ∧
    (veroneseDescMonomials 3 x (e 8) = x 1 * x 2 ^ 2) ∧
    (veroneseDescMonomials 3 x (e 9) = x 2 ^ 3) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := veroneseDescExponent_two_three_list
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [veroneseDescMonomials_apply, h0]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h1]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h2]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h3]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h4]; simp [Fin.prod_univ_three, mul_assoc]
  · rw [veroneseDescMonomials_apply, h5]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h6]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h7]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h8]; simp [Fin.prod_univ_three]
  · rw [veroneseDescMonomials_apply, h9]; simp [Fin.prod_univ_three]

private noncomputable def colTwoThree (a b c : ℕ) (h : a + b + c = 2) :
    Fin (veroneseCatalecticantCols 2 3) :=
  (veroneseDescExponentEquiv 2 2).symm ⟨![a, b, c], by simp [Fin.sum_univ_three]; omega⟩

private lemma veroneseColExponent_colTwoThree (a b c : ℕ) (h : a + b + c = 2) :
    veroneseColExponent 2 3 (colTwoThree a b c h) = ![a, b, c] :=
  veroneseDescExponent_veroneseDescExponentEquiv_symm _

private lemma colTwoThree_lt {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (h₁ : a₁ + b₁ + c₁ = 2)
    (h₂ : a₂ + b₂ + c₂ = 2) (hlt : toLex ![a₂, b₂, c₂] < toLex ![a₁, b₁, c₁]) :
    colTwoThree a₁ b₁ c₁ h₁ < colTwoThree a₂ b₂ c₂ h₂ := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · have h := congrArg (fun k ↦ toLex (veroneseColExponent 2 3 k)) heq
    rw [veroneseColExponent_colTwoThree, veroneseColExponent_colTwoThree] at h
    exact hlt.ne h
  · have h := veroneseDescExponent_strictAnti 2 2 hlt'
    dsimp only at h
    have h1 : veroneseDescExponent 2 2 (colTwoThree a₂ b₂ c₂ h₂) = ![a₂, b₂, c₂] :=
      veroneseDescExponent_veroneseDescExponentEquiv_symm _
    have h2 : veroneseDescExponent 2 2 (colTwoThree a₁ b₁ c₁ h₁) = ![a₁, b₁, c₁] :=
      veroneseDescExponent_veroneseDescExponentEquiv_symm _
    rw [h1, h2] at h
    exact lt_asymm h hlt

private lemma veroneseColExponent_two_three_list :
    let g : Fin 6 → Fin (veroneseCatalecticantCols 2 3) :=
      finCongr veroneseCatalecticantCols_two_three.symm
    (veroneseColExponent 2 3 (g 0) = ![2, 0, 0]) ∧
    (veroneseColExponent 2 3 (g 1) = ![1, 1, 0]) ∧
    (veroneseColExponent 2 3 (g 2) = ![1, 0, 1]) ∧
    (veroneseColExponent 2 3 (g 3) = ![0, 2, 0]) ∧
    (veroneseColExponent 2 3 (g 4) = ![0, 1, 1]) ∧
    (veroneseColExponent 2 3 (g 5) = ![0, 0, 2]) := by
  let f : Fin 6 → Fin (veroneseCatalecticantCols 2 3) :=
    ![colTwoThree 2 0 0 rfl, colTwoThree 1 1 0 rfl, colTwoThree 1 0 1 rfl,
      colTwoThree 0 2 0 rfl, colTwoThree 0 1 1 rfl, colTwoThree 0 0 2 rfl]
  have hf_succ : ∀ i : Fin 5, f i.castSucc < f i.succ := by
    intro i
    fin_cases i <;> apply colTwoThree_lt rfl rfl
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
    · exact ⟨1, fun r hr ↦ by fin_cases r <;> simp_all, by simp⟩
  have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr hf_succ
  let g : Fin 6 → Fin 6 := fun k ↦ finCongr veroneseCatalecticantCols_two_three (f k)
  have hg : StrictMono g := fun i j hij ↦ by
    change (f i).1 < (f j).1
    exact hf hij
  have hg_id : ∀ k : Fin 6, g k = k := by
    have h : ∀ (d : ℕ) (k : Fin 6), 5 - k.1 = d → g k = k := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro k hk
        refine le_antisymm ?_ (hg.id_le k)
        by_contra! hlt
        have hgg : g (g k) = g k := ih (5 - (g k).1) (by omega) (g k) rfl
        exact hlt.ne (hg.injective hgg).symm
    exact fun k ↦ h (5 - k.1) k rfl
  have heq : ∀ k, f k = finCongr veroneseCatalecticantCols_two_three.symm k := fun k ↦ by
    have h := congrArg (finCongr veroneseCatalecticantCols_two_three.symm) (hg_id k)
    simpa [g] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := heq 0; simp only [f, Matrix.cons_val_zero] at h
    rw [← h, veroneseColExponent_colTwoThree]
  · have h := heq 1; simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [← h, veroneseColExponent_colTwoThree]
  · have h := heq 2; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseColExponent_colTwoThree]
  · have h := heq 3; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseColExponent_colTwoThree]
  · have h := heq 4; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseColExponent_colTwoThree]
  · have h := heq 5; simp only [f, Matrix.cons_val] at h; rw [← h, veroneseColExponent_colTwoThree]

/-- Entry-by-entry verification of the $3 \times 6$ monomial matrix $L$ in the worked example
$n = 2, d = 3$. -/
theorem veroneseMonomialMatrix_two_three (R : Type*) [CommRing R] :
    let g : Fin 6 → Fin (veroneseCatalecticantCols 2 3) :=
      finCongr veroneseCatalecticantCols_two_three.symm
    let L := veroneseMonomialMatrix R 2 3
    (L 0 (g 0) = X 0 ^ 3 ∧ L 0 (g 1) = X 0 ^ 2 * X 1 ∧ L 0 (g 2) = X 0 ^ 2 * X 2 ∧
     L 0 (g 3) = X 0 * X 1 ^ 2 ∧ L 0 (g 4) = X 0 * X 1 * X 2 ∧ L 0 (g 5) = X 0 * X 2 ^ 2) ∧
    (L 1 (g 0) = X 0 ^ 2 * X 1 ∧ L 1 (g 1) = X 0 * X 1 ^ 2 ∧ L 1 (g 2) = X 0 * X 1 * X 2 ∧
     L 1 (g 3) = X 1 ^ 3 ∧ L 1 (g 4) = X 1 ^ 2 * X 2 ∧ L 1 (g 5) = X 1 * X 2 ^ 2) ∧
    (L 2 (g 0) = X 0 ^ 2 * X 2 ∧ L 2 (g 1) = X 0 * X 1 * X 2 ∧ L 2 (g 2) = X 0 * X 2 ^ 2 ∧
     L 2 (g 3) = X 1 ^ 2 * X 2 ∧ L 2 (g 4) = X 1 * X 2 ^ 2 ∧ L 2 (g 5) = X 2 ^ 3) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := veroneseColExponent_two_three_list
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c0]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c1]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c2]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c3]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c4]
    simp [Fin.prod_univ_three, mul_assoc]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c5]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c0]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c1]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c2]
    simp [Fin.prod_univ_three, mul_assoc]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c3]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c4]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c5]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c0]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c1]
    simp [Fin.prod_univ_three, mul_assoc]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c2]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c3]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c4]; simp [Fin.prod_univ_three]
  · rw [veroneseMonomialMatrix_apply, veroneseEntryExponent_def, c5]; simp [Fin.prod_univ_three]

/-- Entry-by-entry verification of the $3 \times 6$ coordinate matrix $M$ in the worked example
$n = 2, d = 3$. -/
theorem veroneseCoordMatrix_two_three (R : Type*) [CommRing R] :
    let e : Fin 10 → Fin (veroneseAmbientDim 2 3) := finCongr veroneseAmbientDim_two_three.symm
    let g : Fin 6 → Fin (veroneseCatalecticantCols 2 3) :=
      finCongr veroneseCatalecticantCols_two_three.symm
    let M := veroneseCoordMatrix R 2 3
    (M 0 (g 0) = X (e 0) ∧ M 0 (g 1) = X (e 1) ∧ M 0 (g 2) = X (e 2) ∧
     M 0 (g 3) = X (e 3) ∧ M 0 (g 4) = X (e 4) ∧ M 0 (g 5) = X (e 5)) ∧
    (M 1 (g 0) = X (e 1) ∧ M 1 (g 1) = X (e 3) ∧ M 1 (g 2) = X (e 4) ∧
     M 1 (g 3) = X (e 6) ∧ M 1 (g 4) = X (e 7) ∧ M 1 (g 5) = X (e 8)) ∧
    (M 2 (g 0) = X (e 2) ∧ M 2 (g 1) = X (e 4) ∧ M 2 (g 2) = X (e 5) ∧
     M 2 (g 3) = X (e 7) ∧ M 2 (g 4) = X (e 8) ∧ M 2 (g 5) = X (e 9)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := veroneseDescExponent_two_three_list
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := veroneseColExponent_two_three_list
  dsimp only
  have hidx : ∀ (i : Fin 3) (c : Fin (veroneseCatalecticantCols 2 3)) (k : Fin 10),
      veroneseEntryExponent 2 3 i c = veroneseDescExponent 2 3 (finCongr
        veroneseAmbientDim_two_three.symm k) →
      veroneseCoordMatrix R 2 3 i c = X (finCongr veroneseAmbientDim_two_three.symm k) := by
    intro i c k hk
    rw [veroneseCoordMatrix_apply]
    congr 1
    apply veroneseDescExponent_injective 3
    rw [veroneseDescExponent_veroneseMatrixIndex, hk]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply hidx; rw [veroneseEntryExponent_def, c0, h0]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c1, h1]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c2, h2]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c3, h3]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c4, h4]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c5, h5]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c0, h1]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c1, h3]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c2, h4]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c3, h6]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c4, h7]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c5, h8]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c0, h2]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c1, h4]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c2, h5]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c3, h7]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c4, h8]; ext r; fin_cases r <;> simp
  · apply hidx; rw [veroneseEntryExponent_def, c5, h9]; ext r; fin_cases r <;> simp

end Papers.arxiv_2309_11878
