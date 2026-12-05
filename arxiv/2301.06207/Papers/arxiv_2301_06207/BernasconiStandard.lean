module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Walter, "The Binary Linearization
   Complexity of Pseudo-Boolean Functions", arXiv:2301.06207 (v3),
   https://arxiv.org/abs/2301.06207v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06207.BasicResults
public import Papers.arxiv_2301_06207.BernasconiModel
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Cubic Monomial Bounds for the Standard Bernasconi IP (Section 3.2, Proposition 9)

This module formalizes Section 3.2 (Proposition 9, ) of
Matthias Walter, *The Binary Linearization Complexity of Pseudo-Boolean Functions*
(`arXiv:2301.06207v3`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Uniform $\mathcal{O}(N R^2)$ upper bounds** (`card_bernasconiDeg4Monomials_le`,
   `card_bernasconiAllMonomials_le`, `standardBernasconiIPNumVars_le`,
   `standardBernasconiIPNumConstraints_le`) for all $N, R \in \mathbb{N}$ ($1 \le R$ for vars).
2. **Uniform $\Omega(N R^2)$ lower bounds for $3 \le R \le N$**:
   - $8 \le R \le N$ via the explicit degree-$4$ family `bernasconiCubicWitness`
     (`card_bernasconiDeg4Monomials_ge`);
   - $4 \le R < 8$ via consecutive $4$-tuples (`cubic_le_card_bernasconiDeg4Monomials`);
   - $R = 3$ via degree-$2$ monomials $x_i x_{i+2}$ (`bernasconiFn_three_eq`,
     `mobiusCoeff_bernasconiFn_three_charVec`);
   - combined explicit bounds (`cubic_le_card_highDegSupport_bernasconiFn`,
     `thm_labs_monomials_cubic`) and `Asymptotics.IsTheta` bounds
     (`thm_labs_monomials_cubic_isTheta` and the classical Bernasconi specialization
     `thm_labs_monomials_cubic_isTheta_self`).
3. **Case-1 boundary counterexamples for $R = 1$ and $R = 2$**:
   `bernasconiFn_one_eq_zero`, `bernasconiFn_two_eq_const`, and
   `not_thm_labs_monomials_cubic_of_R_le_two`, showing that Proposition 9 requires $3 \le R \le N$.
4. **Unconditional non-vacuity witness** (`nonvacuity_standard_ip`) on $(N, R) = (5, 3)$ and
   $(N, R) = (8, 8)$.
-/

@[expose] public section

namespace Papers.arxiv_2301_06207

open scoped BigOperators
open Optimization.PseudoBoolean

/-! ### Support Inclusions and Möbius Expansion Helpers -/

section Helpers

lemma bernasconiDeg4Monomials_subset_highDegSupport (N R : ℕ) :
    bernasconiDeg4Monomials N R ⊆ highDegSupport (bernasconiFn N R) := by
  intro α hα
  rw [mem_bernasconiDeg4Monomials_iff] at hα
  exact mem_highDegSupport_iff.mpr ⟨by omega, hα.2⟩

lemma highDegSupport_bernasconiFn_subset_all (N R : ℕ) :
    highDegSupport (bernasconiFn N R) ⊆ bernasconiAllMonomials N R := by
  intro α hα
  exact mem_bernasconiAllMonomials_iff.mpr (mem_highDegSupport_iff.mp hα).2

/-- Every linearization of $f^{\text{bern}}_{N,R}$ over $\mathcal{M}$ uses at least
$|\text{bernasconiDeg4Monomials}\,N\,R|$ auxiliary functions. -/
theorem card_bernasconiDeg4Monomials_le_linComplexityNat (N R : ℕ) :
    (bernasconiDeg4Monomials N R).card ≤
      linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) := by
  rw [linComplexityNat_monomialFamily_eq]
  exact Finset.card_le_card (bernasconiDeg4Monomials_subset_highDegSupport N R)

private lemma mobiusCoeff_add {ι : Type*} [Fintype ι]
    (f g : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (f + g) α = mobiusCoeff f α + mobiusCoeff g α :=
  congr_fun (evalCubeLinearEquiv.symm.map_add f g) α

private lemma mobiusCoeff_sub {ι : Type*} [Fintype ι]
    (f g : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (f - g) α = mobiusCoeff f α - mobiusCoeff g α :=
  congr_fun (evalCubeLinearEquiv.symm.map_sub f g) α

private lemma mobiusCoeff_smul {ι : Type*} [Fintype ι]
    (c : ℝ) (f : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (c • f) α = c * mobiusCoeff f α :=
  congr_fun (evalCubeLinearEquiv.symm.map_smul c f) α

private lemma mobiusCoeff_finset_sum {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (F : κ → (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (fun x ↦ ∑ k ∈ s, F k x) α = ∑ k ∈ s, mobiusCoeff (F k) α := by
  have hEq : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rw [hEq, ← evalCubeLinearEquiv_symm_apply, map_sum, Finset.sum_apply]; rfl

private lemma bernasconiFn_eq_sum_domainID (N R : ℕ) :
    bernasconiFn N R = fun x ↦ ∑ p ∈ domainID N R,
      ∑ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)), ∑ j' ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
        bernasconiPairAt N j p.2 x * bernasconiPairAt N j' p.2 x := by
  ext x
  rw [bernasconiFn_def, domainID_def, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [bernasconiLagSum_def, sq, Finset.sum_mul_sum]

private lemma exists_mem_domainID_of_mobiusCoeff_ne_zero {N R : ℕ} {α : Fin N → Bool}
    (h : mobiusCoeff (bernasconiFn N R) α ≠ 0) :
    ∃ p ∈ domainID N R,
      ∃ j ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
        ∃ j' ∈ Finset.Ico p.1 (p.1 + (R - p.2)),
          ∃ (h1 : j + p.2 < N) (h2 : j' + p.2 < N),
            mobiusCoeff (fun x ↦ pairCorrFn ⟨j, by omega⟩ ⟨j + p.2, h1⟩ x *
              pairCorrFn ⟨j', by omega⟩ ⟨j' + p.2, h2⟩ x) α ≠ 0 := by
  rw [bernasconiFn_eq_sum_domainID, mobiusCoeff_finset_sum] at h
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mobiusCoeff_finset_sum] at hpne
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  rw [mobiusCoeff_finset_sum] at hjne
  obtain ⟨j', hj', hj'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjne
  have h1 : j + p.2 < N := add_lt_of_mem_domainID hp hj
  have h2 : j' + p.2 < N := add_lt_of_mem_domainID hp hj'
  have hfn : (fun x ↦ bernasconiPairAt N j p.2 x * bernasconiPairAt N j' p.2 x) =
      fun x ↦ pairCorrFn ⟨j, by omega⟩ ⟨j + p.2, h1⟩ x *
        pairCorrFn ⟨j', by omega⟩ ⟨j' + p.2, h2⟩ x := by
    ext x; rw [bernasconiPairAt_of_lt h1, bernasconiPairAt_of_lt h2]
  exact ⟨p, hp, j, hj, j', hj', h1, h2, hfn ▸ hj'ne⟩

end Helpers

/-! ### Uniform $\mathcal{O}(N R^2)$ Upper Bounds -/

section UpperBounds

private def optSingleton (N : ℕ) (b : Bool) (k : ℕ) : Finset (Fin N) :=
  if h : b = true ∧ k < N then {⟨k, h.2⟩} else ∅

private lemma mem_optSingleton_iff {N : ℕ} {b : Bool} {k : ℕ} (hk : k < N) (x : Fin N) :
    x ∈ optSingleton N b k ↔ b = true ∧ x = ⟨k, hk⟩ := by
  unfold optSingleton
  by_cases hb : b = true
  · have hcond : b = true ∧ k < N := ⟨hb, hk⟩
    simp [hcond]
  · simp [hb]

private def decodeMonomial (N R : ℕ)
    (t : Fin N × Fin R × Fin (2 * R) × Bool × Bool × Bool × Bool) : Fin N → Bool :=
  let (j, d, off, b0, b1, b2, b3) := t
  let j' := j.1 + off.1 - R
  charVec (optSingleton N b0 j.1 ∪ optSingleton N b1 (j.1 + d.1) ∪
    optSingleton N b2 j' ∪ optSingleton N b3 (j' + d.1))

private lemma decodeMonomial_witness {N R : ℕ} {α : Fin N → Bool}
    (hα : mobiusCoeff (bernasconiFn N R) α ≠ 0) :
    ∃ (u₀ : Fin N) (d : Fin R) (off : Fin (2 * R))
      (h1 : u₀.1 + d.1 < N) (h2 : u₀.1 + off.1 - R < N)
      (h3 : u₀.1 + off.1 - R + d.1 < N),
      BooleanFunction.boolSupport α ⊆
        {u₀, ⟨u₀.1 + d.1, h1⟩, ⟨u₀.1 + off.1 - R, h2⟩,
          ⟨u₀.1 + off.1 - R + d.1, h3⟩} ∧
      decodeMonomial N R (u₀, d, off, α u₀, α ⟨u₀.1 + d.1, h1⟩,
        α ⟨u₀.1 + off.1 - R, h2⟩, α ⟨u₀.1 + off.1 - R + d.1, h3⟩) = α := by
  obtain ⟨p, hp, j, hj, j', hj', h1, h2, hmul⟩ := exists_mem_domainID_of_mobiusCoeff_ne_zero hα
  have hp' := mem_domainID_iff.mp hp
  have hj_ico := Finset.mem_Ico.mp hj
  have hj'_ico := Finset.mem_Ico.mp hj'
  have hsub := mobiusCoeff_pairCorrFn_mul_subset hmul
  let u₀ : Fin N := ⟨j, by omega⟩
  let d : Fin R := ⟨p.2, hp'.2.2⟩
  let off : Fin (2 * R) := ⟨j' + R - j, by omega⟩
  have hj'_eq : u₀.1 + off.1 - R = j' := by dsimp [u₀, off]; omega
  have h1' : u₀.1 + d.1 < N := by dsimp [u₀, d]; exact h1
  have h2' : u₀.1 + off.1 - R < N := by rw [hj'_eq]; omega
  have h3' : u₀.1 + off.1 - R + d.1 < N := by rw [hj'_eq]; dsimp [d]; exact h2
  let u₁ : Fin N := ⟨u₀.1 + d.1, h1'⟩
  let u₂ : Fin N := ⟨u₀.1 + off.1 - R, h2'⟩
  let u₃ : Fin N := ⟨u₀.1 + off.1 - R + d.1, h3'⟩
  have hsub' : BooleanFunction.boolSupport α ⊆ {u₀, u₁, u₂, u₃} := by
    refine hsub.trans ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [Fin.ext_iff, u₀, u₁, u₂, u₃, d, hj'_eq]
  refine ⟨u₀, d, off, h1', h2', h3', hsub', ?_⟩
  have hS :
      optSingleton N (α u₀) u₀.1 ∪ optSingleton N (α u₁) (u₀.1 + d.1) ∪
        optSingleton N (α u₂) (u₀.1 + off.1 - R) ∪
        optSingleton N (α u₃) (u₀.1 + off.1 - R + d.1) =
      BooleanFunction.boolSupport α := by
    ext x
    simp only [Finset.mem_union, mem_optSingleton_iff u₀.2, mem_optSingleton_iff h1',
      mem_optSingleton_iff h2', mem_optSingleton_iff h3', BooleanFunction.mem_boolSupport_iff]
    constructor
    · rintro (((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩) <;> exact h
    · intro hx
      have hxmem := hsub' (BooleanFunction.mem_boolSupport_iff.mpr hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
      rcases hxmem with rfl | rfl | rfl | rfl
      · left; left; left; exact ⟨hx, rfl⟩
      · left; left; right; exact ⟨hx, rfl⟩
      · left; right; exact ⟨hx, rfl⟩
      · right; exact ⟨hx, rfl⟩
  change charVec (optSingleton N (α u₀) u₀.1 ∪ optSingleton N (α u₁) (u₀.1 + d.1) ∪
    optSingleton N (α u₂) (u₀.1 + off.1 - R) ∪
    optSingleton N (α u₃) (u₀.1 + off.1 - R + d.1)) = α
  rw [hS, charVec_boolSupport]

/-- Uniform $\mathcal{O}(N R^2)$ upper bound on all nonzero monomials of $f^{\text{bern}}_{N,R}$
(Proposition 9). -/
theorem card_bernasconiAllMonomials_le (N R : ℕ) :
    (bernasconiAllMonomials N R).card ≤ 32 * N * R ^ 2 := by
  classical
  have hsub : bernasconiAllMonomials N R ⊆ Finset.univ.image (decodeMonomial N R) := by
    intro α hα
    obtain ⟨u₀, d, off, h1, h2, h3, -, hdec⟩ :=
      decodeMonomial_witness (mem_bernasconiAllMonomials_iff.mp hα)
    exact Finset.mem_image.mpr
      ⟨(u₀, d, off, α u₀, α ⟨u₀.1 + d.1, h1⟩, α ⟨u₀.1 + off.1 - R, h2⟩,
        α ⟨u₀.1 + off.1 - R + d.1, h3⟩), Finset.mem_univ _, hdec⟩
  calc
    (bernasconiAllMonomials N R).card
        ≤ (Finset.univ.image (decodeMonomial N R)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin N × Fin R × Fin (2 * R) × Bool × Bool × Bool × Bool)).card :=
      Finset.card_image_le
    _ = 32 * N * R ^ 2 := by simp [sq]; ring

/-- Uniform $\mathcal{O}(N R^2)$ upper bound on degree-$4$ monomials of $f^{\text{bern}}_{N,R}$
(Proposition 9). -/
theorem card_bernasconiDeg4Monomials_le (N R : ℕ) :
    (bernasconiDeg4Monomials N R).card ≤ 2 * N * R ^ 2 := by
  classical
  let dec4 : Fin N × Fin R × Fin (2 * R) → (Fin N → Bool) := fun s ↦
    decodeMonomial N R (s.1, s.2.1, s.2.2, true, true, true, true)
  have hsub : bernasconiDeg4Monomials N R ⊆ Finset.univ.image dec4 := by
    intro α hα
    obtain ⟨hdeg, hne⟩ := mem_bernasconiDeg4Monomials_iff.mp hα
    obtain ⟨u₀, d, off, h1, h2, h3, hsupp, hdec⟩ := decodeMonomial_witness hne
    let u₁ : Fin N := ⟨u₀.1 + d.1, h1⟩
    let u₂ : Fin N := ⟨u₀.1 + off.1 - R, h2⟩
    let u₃ : Fin N := ⟨u₀.1 + off.1 - R + d.1, h3⟩
    have hcard4 : ({u₀, u₁, u₂, u₃} : Finset (Fin N)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    have hEq : BooleanFunction.boolSupport α = {u₀, u₁, u₂, u₃} :=
      Finset.eq_of_subset_of_card_le hsupp (by rw [← monomialDeg_def, hdeg]; exact hcard4)
    have ht0 : α u₀ = true := BooleanFunction.mem_boolSupport_iff.mp (hEq ▸ by simp)
    have ht1 : α u₁ = true := BooleanFunction.mem_boolSupport_iff.mp (hEq ▸ by simp)
    have ht2 : α u₂ = true := BooleanFunction.mem_boolSupport_iff.mp (hEq ▸ by simp)
    have ht3 : α u₃ = true := BooleanFunction.mem_boolSupport_iff.mp (hEq ▸ by simp)
    refine Finset.mem_image.mpr ⟨(u₀, d, off), Finset.mem_univ _, ?_⟩
    dsimp [dec4]
    rw [ht0, ht1, ht2, ht3] at hdec
    exact hdec
  calc
    (bernasconiDeg4Monomials N R).card
        ≤ (Finset.univ.image dec4).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin N × Fin R × Fin (2 * R))).card := Finset.card_image_le
    _ = 2 * N * R ^ 2 := by simp [sq]; ring

/-- Uniform $\mathcal{O}(N R^2)$ upper bound on binary variables in `\eqref{ip_bernasconi_standard}`
for $1 \le R$. -/
theorem standardBernasconiIPNumVars_le {N R : ℕ} (hR : 1 ≤ R) :
    standardBernasconiIPNumVars N R ≤ 33 * N * R ^ 2 := by
  change N + (bernasconiAllMonomials N R).card ≤ 33 * N * R ^ 2
  have hN : N ≤ N * R ^ 2 := Nat.le_mul_of_pos_right N (pow_pos hR 2)
  have hcard := card_bernasconiAllMonomials_le N R
  calc
    N + (bernasconiAllMonomials N R).card ≤ N * R ^ 2 + 32 * N * R ^ 2 := Nat.add_le_add hN hcard
    _ = 33 * N * R ^ 2 := by ring

/-- Uniform $\mathcal{O}(N R^2)$ upper bound on constraints in `\eqref{ip_bernasconi_standard}`. -/
theorem standardBernasconiIPNumConstraints_le (N R : ℕ) :
    standardBernasconiIPNumConstraints N R ≤ 160 * N * R ^ 2 := by
  change (∑ α ∈ bernasconiAllMonomials N R, (monomialDeg α + 1)) ≤ 160 * N * R ^ 2
  calc
    ∑ α ∈ bernasconiAllMonomials N R, (monomialDeg α + 1)
        ≤ ∑ _α ∈ bernasconiAllMonomials N R, 5 :=
      Finset.sum_le_sum fun α hα ↦
        Nat.succ_le_succ (monomialDeg_le_four_of_mem_bernasconiAllMonomials hα)
    _ = 5 * (bernasconiAllMonomials N R).card := by simp [mul_comm]
    _ ≤ 5 * (32 * N * R ^ 2) := Nat.mul_le_mul_left 5 (card_bernasconiAllMonomials_le N R)
    _ = 160 * N * R ^ 2 := by ring

end UpperBounds

/-! ### Uniform $\Omega(N R^2)$ Lower Bounds ($3 \le R \le N$) and Proposition 9 -/

section LowerBounds

/-- Explicit degree-$4$ monomial family constructed in the proof of Proposition 9
(Section 3.2, `Binary-Linearizations.tex:387-391`), indexed by
$(i, j, d) \in \mathrm{Fin}\,(N / 4) \times \mathrm{Fin}\,(R / 4) \times \mathrm{Fin}\,(R / 4)$. -/
def bernasconiCubicWitness (N R : ℕ)
    (t : Fin (N / 4) × Fin (R / 4) × Fin (R / 4)) : Fin N → Bool :=
  if h : t.1.1 + (R / 4 + 1 + t.2.1.1) + (t.2.2.1 + 1) < N then
    charVec {⟨t.1.1, by omega⟩, ⟨t.1.1 + (t.2.2.1 + 1), by omega⟩,
      ⟨t.1.1 + (R / 4 + 1 + t.2.1.1), by omega⟩,
      ⟨t.1.1 + (R / 4 + 1 + t.2.1.1) + (t.2.2.1 + 1), h⟩}
  else
    zeroVec (Fin N)

private lemma bernasconiCubicWitness_eq {N R : ℕ} (hRN : R ≤ N)
    (i : Fin (N / 4)) (j d : Fin (R / 4)) :
    bernasconiCubicWitness N R (i, j, d) =
      charVec {⟨i.1, by have := i.2; omega⟩,
        ⟨i.1 + (d.1 + 1), by have := i.2; have := d.2; omega⟩,
        ⟨i.1 + (R / 4 + 1 + j.1), by have := i.2; have := j.2; omega⟩,
        ⟨i.1 + (R / 4 + 1 + j.1) + (d.1 + 1),
          by have := i.2; have := j.2; have := d.2; omega⟩} := by
  have hi := i.2; have hj := j.2; have hd := d.2
  have hlt : i.1 + (R / 4 + 1 + j.1) + (d.1 + 1) < N := by omega
  unfold bernasconiCubicWitness
  split_ifs with h
  · rfl
  · exact False.elim (h hlt)

lemma bernasconiCubicWitness_mem_deg4Monomials {N R : ℕ} (hRN : R ≤ N)
    (t : Fin (N / 4) × Fin (R / 4) × Fin (R / 4)) :
    bernasconiCubicWitness N R t ∈ bernasconiDeg4Monomials N R := by
  rcases t with ⟨i, j, d⟩
  have hi : i.1 < N / 4 := i.2; have hj : j.1 < R / 4 := j.2; have hd : d.1 < R / 4 := d.2
  let k := R / 4
  have hlt : i.1 + (k + 1 + j.1) + (d.1 + 1) < N := by omega
  let p : Fin N := ⟨i.1, by omega⟩
  let q : Fin N := ⟨i.1 + (d.1 + 1), by omega⟩
  let r : Fin N := ⟨i.1 + (k + 1 + j.1), by omega⟩
  let s : Fin N := ⟨i.1 + (k + 1 + j.1) + (d.1 + 1), hlt⟩
  have hpq : p < q := by change i.1 < i.1 + (d.1 + 1); omega
  have hqr : q < r := by change i.1 + (d.1 + 1) < i.1 + (k + 1 + j.1); omega
  have hrs : r < s := by change i.1 + (k + 1 + j.1) < i.1 + (k + 1 + j.1) + (d.1 + 1); omega
  have hsum : p.1 + s.1 = q.1 + r.1 := by dsimp [p, q, r, s]; omega
  have hR : s.1 - p.1 < R := by dsimp [p, s, k]; omega
  rw [bernasconiCubicWitness_eq hRN i j d, mem_bernasconiDeg4Monomials_iff]
  exact ⟨monomialDeg_charVec_four hpq hqr hrs,
    (mobiusCoeff_bernasconiFn_charVec_four_ne_zero_iff hRN hpq hqr hrs).mpr ⟨hsum, hR⟩⟩

lemma bernasconiCubicWitness_injective {N R : ℕ} (hRN : R ≤ N) :
    Function.Injective (bernasconiCubicWitness N R) := by
  rintro ⟨i₁, j₁, d₁⟩ ⟨i₂, j₂, d₂⟩ hEq
  have hi1 : i₁.1 < N / 4 := i₁.2; have hj1 : j₁.1 < R / 4 := j₁.2; have hd1 : d₁.1 < R / 4 := d₁.2
  have hi2 : i₂.1 < N / 4 := i₂.2; have hj2 : j₂.1 < R / 4 := j₂.2; have hd2 : d₂.1 < R / 4 := d₂.2
  let k := R / 4
  have hlt1 : i₁.1 + (k + 1 + j₁.1) + (d₁.1 + 1) < N := by omega
  have hlt2 : i₂.1 + (k + 1 + j₂.1) + (d₂.1 + 1) < N := by omega
  rw [bernasconiCubicWitness_eq hRN i₁ j₁ d₁, bernasconiCubicWitness_eq hRN i₂ j₂ d₂] at hEq
  have hsupp := congr_arg BooleanFunction.boolSupport hEq
  rw [boolSupport_charVec, boolSupport_charVec] at hsupp
  let p₁ : Fin N := ⟨i₁.1, by omega⟩
  let q₁ : Fin N := ⟨i₁.1 + (d₁.1 + 1), by omega⟩
  let r₁ : Fin N := ⟨i₁.1 + (k + 1 + j₁.1), by omega⟩
  let s₁ : Fin N := ⟨i₁.1 + (k + 1 + j₁.1) + (d₁.1 + 1), hlt1⟩
  let p₂ : Fin N := ⟨i₂.1, by omega⟩
  let q₂ : Fin N := ⟨i₂.1 + (d₂.1 + 1), by omega⟩
  let r₂ : Fin N := ⟨i₂.1 + (k + 1 + j₂.1), by omega⟩
  let s₂ : Fin N := ⟨i₂.1 + (k + 1 + j₂.1) + (d₂.1 + 1), hlt2⟩
  have hmem : ∀ x : Fin N, x ∈ ({p₁, q₁, r₁, s₁} : Finset (Fin N)) ↔
      x ∈ ({p₂, q₂, r₂, s₂} : Finset (Fin N)) := fun x ↦ by rw [hsupp]
  have h1 := (hmem p₁).mp (by simp); have h2 := (hmem q₁).mp (by simp)
  have h3 := (hmem r₁).mp (by simp); have h4 := (hmem p₂).mpr (by simp)
  have h5 := (hmem q₂).mpr (by simp); have h6 := (hmem r₂).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂] at h1 h2 h3 h4 h5 h6
  have hi : i₁ = i₂ := Fin.ext (by omega)
  have hj : j₁ = j₂ := Fin.ext (by omega)
  have hd : d₁ = d₂ := Fin.ext (by omega)
  subst hi; subst hj; subst hd; rfl

/-- Lower bound $\lfloor N / 4 \rfloor \lfloor R / 4 \rfloor^2$ on degree-$4$ monomials of
$f^{\text{bern}}_{N,R}$ for $R \le N$. -/
theorem card_bernasconiDeg4Monomials_ge {N R : ℕ} (hRN : R ≤ N) :
    (N / 4) * (R / 4) ^ 2 ≤ (bernasconiDeg4Monomials N R).card := by
  classical
  have hsub : Finset.univ.image (bernasconiCubicWitness N R) ⊆ bernasconiDeg4Monomials N R := by
    intro α hα
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hα
    exact bernasconiCubicWitness_mem_deg4Monomials hRN t
  calc
    (N / 4) * (R / 4) ^ 2
        = (Finset.univ : Finset (Fin (N / 4) × Fin (R / 4) × Fin (R / 4))).card := by
      simp [sq]
    _ = (Finset.univ.image (bernasconiCubicWitness N R)).card :=
      (Finset.card_image_of_injective _ (bernasconiCubicWitness_injective hRN)).symm
    _ ≤ (bernasconiDeg4Monomials N R).card := Finset.card_le_card hsub

private lemma card_bernasconiDeg4Monomials_ge_sub_three {N R : ℕ} (hR : 4 ≤ R) (hRN : R ≤ N) :
    N - 3 ≤ (bernasconiDeg4Monomials N R).card := by
  classical
  let w : Fin (N - 3) → (Fin N → Bool) := fun i ↦
    charVec {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨i.1 + 2, by omega⟩, ⟨i.1 + 3, by omega⟩}
  have hinj : Function.Injective w := by
    intro i₁ i₂ hEq
    have hsupp := congr_arg BooleanFunction.boolSupport hEq
    dsimp [w] at hsupp
    rw [boolSupport_charVec, boolSupport_charVec] at hsupp
    have hm1 := (Finset.ext_iff.mp hsupp ⟨i₁.1, by omega⟩).mp (by simp)
    have hm2 := (Finset.ext_iff.mp hsupp ⟨i₂.1, by omega⟩).mpr (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1 hm2
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image w ⊆ bernasconiDeg4Monomials N R := by
    intro α hα
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    let p : Fin N := ⟨i.1, by omega⟩
    let q : Fin N := ⟨i.1 + 1, by omega⟩
    let r : Fin N := ⟨i.1 + 2, by omega⟩
    let s : Fin N := ⟨i.1 + 3, by omega⟩
    have hpq : p < q := by change i.1 < i.1 + 1; omega
    have hqr : q < r := by change i.1 + 1 < i.1 + 2; omega
    have hrs : r < s := by change i.1 + 2 < i.1 + 3; omega
    rw [mem_bernasconiDeg4Monomials_iff]
    refine ⟨monomialDeg_charVec_four hpq hqr hrs,
      (mobiusCoeff_bernasconiFn_charVec_four_ne_zero_iff hRN hpq hqr hrs).mpr ⟨?_, ?_⟩⟩
    · change i.1 + (i.1 + 3) = (i.1 + 1) + (i.1 + 2); omega
    · change (i.1 + 3) - i.1 < R; omega
  calc
    N - 3 = (Finset.univ : Finset (Fin (N - 3))).card := by simp
    _ = (Finset.univ.image w).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (bernasconiDeg4Monomials N R).card := Finset.card_le_card hsub

/-- Positive cubic lower bound $N R^2 \le 216 \cdot |\mathrm{bernasconiDeg4Monomials}\,N\,R|$
for all $4 \le R \le N$. -/
theorem cubic_le_card_bernasconiDeg4Monomials {N R : ℕ} (hR : 4 ≤ R) (hRN : R ≤ N) :
    N * R ^ 2 ≤ 216 * (bernasconiDeg4Monomials N R).card := by
  by_cases h8 : R < 8
  · have hN4 : N ≤ 4 * (N - 3) := by omega
    have hR2 : R ^ 2 ≤ 49 := by
      have hR7 : R ≤ 7 := by omega
      nlinarith
    have hmul : N * R ^ 2 ≤ 196 * (N - 3) := by nlinarith
    exact hmul.trans (by
      have hge := card_bernasconiDeg4Monomials_ge_sub_three hR hRN
      omega)
  · have hN6 : N ≤ 6 * (N / 4) := by omega
    have hR6 : R ≤ 6 * (R / 4) := by omega
    have hR2 : R ^ 2 ≤ 36 * (R / 4) ^ 2 := by nlinarith
    have hmul : N * R ^ 2 ≤ 216 * ((N / 4) * (R / 4) ^ 2) := by
      calc
        N * R ^ 2 ≤ (6 * (N / 4)) * (36 * (R / 4) ^ 2) := Nat.mul_le_mul hN6 hR2
        _ = 216 * ((N / 4) * (R / 4) ^ 2) := by ring
    exact hmul.trans (Nat.mul_le_mul_left 216 (card_bernasconiDeg4Monomials_ge hRN))

private lemma pairCorrFn_sq {N : ℕ} (a b : Fin N) (x : Fin N → Bool) :
    (pairCorrFn a b x) ^ 2 = 1 := by
  rw [pairCorrFn_eq_boolToSpin_mul, mul_pow, boolToSpin_sq, boolToSpin_sq, mul_one]

private lemma pairCorrFn_mul_mid {N : ℕ} (a b c : Fin N) (x : Fin N → Bool) :
    pairCorrFn a b x * pairCorrFn b c x = pairCorrFn a c x := by
  rw [pairCorrFn_eq_boolToSpin_mul, pairCorrFn_eq_boolToSpin_mul, pairCorrFn_eq_boolToSpin_mul]
  calc
    boolToSpin (x a) * boolToSpin (x b) * (boolToSpin (x b) * boolToSpin (x c))
        = boolToSpin (x a) * (boolToSpin (x b)) ^ 2 * boolToSpin (x c) := by ring
    _ = boolToSpin (x a) * boolToSpin (x c) := by rw [boolToSpin_sq, mul_one]

/-- Explicit expansion of $f^{\text{bern}}_{N,3}(x)$ for $N \ge 3$ over `Fin (N - 2)`:
each window $i_0 \in \{0, \dots, N-3\}$ contributes $3 + 2\,\mathrm{pairCorr}_{i_0, i_0+2}(x)$. -/
lemma bernasconiFn_three_eq {N : ℕ} (hN : 3 ≤ N) (x : Fin N → Bool) :
    bernasconiFn N 3 x =
      ∑ i₀ : Fin (N - 2), (3 + 2 * pairCorrFn ⟨i₀.1, by omega⟩ ⟨i₀.1 + 2, by omega⟩ x) := by
  rw [bernasconiFn_def]
  have hicoN : Finset.Ico 0 (N + 1 - 3) = Finset.range (N - 2) := by
    rw [show N + 1 - 3 = N - 2 by omega]; exact Nat.Ico_zero_eq_range _
  have hico3 : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  rw [hicoN, hico3, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [Finset.sum_pair (by decide), bernasconiLagSum_def, bernasconiLagSum_def]
  have h1 : Finset.Ico i₀.1 (i₀.1 + (3 - 1)) = {i₀.1, i₀.1 + 1} := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : Finset.Ico i₀.1 (i₀.1 + (3 - 2)) = {i₀.1} := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [h1, h2, Finset.sum_pair (by omega), Finset.sum_singleton,
    bernasconiPairAt_of_lt (by omega : i₀.1 + 1 < N),
    bernasconiPairAt_of_lt (by omega : i₀.1 + 1 + 1 < N),
    bernasconiPairAt_of_lt (by omega : i₀.1 + 2 < N)]
  let a : Fin N := ⟨i₀.1, by omega⟩
  let b : Fin N := ⟨i₀.1 + 1, by omega⟩
  let c : Fin N := ⟨i₀.1 + 2, by omega⟩
  have hbc : (⟨i₀.1 + 1 + 1, by omega⟩ : Fin N) = c := by ext; simp [c]
  rw [hbc]
  calc
    (pairCorrFn a b x + pairCorrFn b c x) ^ 2 + (pairCorrFn a c x) ^ 2
        = (pairCorrFn a b x) ^ 2 + 2 * (pairCorrFn a b x * pairCorrFn b c x) +
            (pairCorrFn b c x) ^ 2 + (pairCorrFn a c x) ^ 2 := by ring
    _ = 1 + 2 * pairCorrFn a c x + 1 + 1 := by
      rw [pairCorrFn_sq, pairCorrFn_sq, pairCorrFn_sq, pairCorrFn_mul_mid]
    _ = 3 + 2 * pairCorrFn a c x := by ring

/-- Range-indexed form of `bernasconiFn_three_eq` for $N \ge 3$. -/
lemma bernasconiFn_three_eq_range {N : ℕ} (hN : 3 ≤ N) (x : Fin N → Bool) :
    bernasconiFn N 3 x =
      ∑ i₀ ∈ Finset.range (N - 2), (3 + 2 * bernasconiPairAt N i₀ 2 x) := by
  rw [bernasconiFn_three_eq hN x, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i₀ _ ↦ by rw [bernasconiPairAt_of_lt (by omega : i₀.1 + 2 < N)]

private lemma mobiusCoeff_monomialFn_of_card_lt {N : ℕ} {I : Finset (Fin N)}
    {α : Fin N → Bool} (h : I.card < monomialDeg α) :
    mobiusCoeff (monomialFn I) α = 0 := by
  classical
  rw [mobiusCoeff_monomialFn_boolSupport]
  have hne : BooleanFunction.boolSupport α ≠ I := fun hEq ↦ by
    rw [monomialDeg_def, hEq] at h; exact lt_irrefl _ h
  simp [hne]

private lemma mobiusCoeff_three_add_two_pairCorrFn {N : ℕ} (a b : Fin N)
    {α : Fin N → Bool} (hα : monomialDeg α = 2) :
    mobiusCoeff (fun x ↦ 3 + 2 * pairCorrFn a b x) α =
      if BooleanFunction.boolSupport α = {a, b} then 8 else 0 := by
  have hfn : (fun x ↦ 3 + 2 * pairCorrFn a b x) =
      (8 : ℝ) • monomialFn {a, b} - (4 : ℝ) • monomialFn {a} -
        (4 : ℝ) • monomialFn {b} + (5 : ℝ) • monomialFn ∅ := by
    ext x
    have hpc := congr_fun (pairCorrFn_eq_monomialFn a b) x
    have h0 : monomialFn (∅ : Finset (Fin N)) x = 1 := by simp [monomialFn_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpc ⊢
    rw [hpc, h0]
    ring
  rw [hfn, mobiusCoeff_add, mobiusCoeff_sub, mobiusCoeff_sub, mobiusCoeff_smul,
    mobiusCoeff_smul, mobiusCoeff_smul, mobiusCoeff_smul,
    mobiusCoeff_monomialFn_boolSupport,
    mobiusCoeff_monomialFn_of_card_lt (I := {a}) (by simp [hα]),
    mobiusCoeff_monomialFn_of_card_lt (I := {b}) (by simp [hα]),
    mobiusCoeff_monomialFn_of_card_lt (I := ∅) (by simp [hα])]
  split_ifs <;> ring

/-- In the case $R = 3$ ($N \ge 3$), each quadratic monomial $x_{k_0} x_{k_0 + 2}$ has
Möbius coefficient $8 \ne 0$ in $f^{\text{bern}}_{N,3}$. -/
lemma mobiusCoeff_bernasconiFn_three_charVec {N : ℕ} (hN : 3 ≤ N) (k₀ : Fin (N - 2)) :
    mobiusCoeff (bernasconiFn N 3)
      (charVec {⟨k₀.1, by omega⟩, ⟨k₀.1 + 2, by omega⟩}) = 8 := by
  classical
  let a₀ : Fin N := ⟨k₀.1, by omega⟩
  let b₀ : Fin N := ⟨k₀.1 + 2, by omega⟩
  let α : Fin N → Bool := charVec {a₀, b₀}
  have hdeg : monomialDeg α = 2 := by
    rw [monomialDeg_def, boolSupport_charVec, Finset.card_pair]
    intro hEq; have := congr_arg Fin.val hEq; dsimp [a₀, b₀] at this; omega
  have hfn : bernasconiFn N 3 = fun x ↦
      ∑ i₀ : Fin (N - 2), (3 + 2 * pairCorrFn ⟨i₀.1, by omega⟩ ⟨i₀.1 + 2, by omega⟩ x) :=
    funext (bernasconiFn_three_eq hN)
  change mobiusCoeff (bernasconiFn N 3) α = 8
  rw [hfn, mobiusCoeff_finset_sum]
  rw [Finset.sum_eq_single k₀]
  · rw [mobiusCoeff_three_add_two_pairCorrFn _ _ hdeg, boolSupport_charVec]
    simp [a₀, b₀]
  · intro i₀ _ hne
    rw [mobiusCoeff_three_add_two_pairCorrFn _ _ hdeg, boolSupport_charVec]
    have hset : ({a₀, b₀} : Finset (Fin N)) ≠ {⟨i₀.1, by omega⟩, ⟨i₀.1 + 2, by omega⟩} := by
      intro hEq
      have hm1 := (Finset.ext_iff.mp hEq a₀).mp (by simp)
      have hm2 := (Finset.ext_iff.mp hEq ⟨i₀.1, by omega⟩).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a₀, b₀] at hm1 hm2
      exact hne (Fin.ext (by omega))
    simp [hset]
  · intro hk; exact False.elim (hk (Finset.mem_univ k₀))

private lemma card_highDegSupport_bernasconiFn_three_ge {N : ℕ} (hN : 3 ≤ N) :
    N - 2 ≤ (highDegSupport (bernasconiFn N 3)).card := by
  classical
  let w : Fin (N - 2) → (Fin N → Bool) := fun k₀ ↦
    charVec {⟨k₀.1, by omega⟩, ⟨k₀.1 + 2, by omega⟩}
  have hinj : Function.Injective w := by
    intro k₁ k₂ hEq
    have hsupp := congr_arg BooleanFunction.boolSupport hEq
    dsimp [w] at hsupp
    rw [boolSupport_charVec, boolSupport_charVec] at hsupp
    have hm1 := (Finset.ext_iff.mp hsupp ⟨k₁.1, by omega⟩).mp (by simp)
    have hm2 := (Finset.ext_iff.mp hsupp ⟨k₂.1, by omega⟩).mpr (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1 hm2
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image w ⊆ highDegSupport (bernasconiFn N 3) := by
    intro α hα
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hα
    refine mem_highDegSupport_iff.mpr ⟨?_, ?_⟩
    · dsimp [w]
      rw [monomialDeg_def, boolSupport_charVec, Finset.card_pair]
      intro hEq; have := congr_arg Fin.val hEq; dsimp at this; omega
    · dsimp [w]
      rw [mobiusCoeff_bernasconiFn_three_charVec hN k₀]
      norm_num
  calc
    N - 2 = (Finset.univ : Finset (Fin (N - 2))).card := by simp
    _ = (Finset.univ.image w).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (highDegSupport (bernasconiFn N 3)).card := Finset.card_le_card hsub

/-- Uniform lower bound $N R^2 \le 216 \cdot |\mathrm{highDegSupport}\,(f^{\text{bern}}_{N,R})|$
for all $3 \le R \le N$. -/
theorem cubic_le_card_highDegSupport_bernasconiFn {N R : ℕ} (hR : 3 ≤ R) (hRN : R ≤ N) :
    N * R ^ 2 ≤ 216 * (highDegSupport (bernasconiFn N R)).card := by
  by_cases h3 : R = 3
  · subst h3
    have hN3 : N ≤ 3 * (N - 2) := by omega
    have hmul : N * 3 ^ 2 ≤ 27 * (N - 2) := by nlinarith
    have hcard := card_highDegSupport_bernasconiFn_three_ge hRN
    exact hmul.trans (by omega)
  · have h4 : 4 ≤ R := by omega
    have hle := Finset.card_le_card (bernasconiDeg4Monomials_subset_highDegSupport N R)
    exact (cubic_le_card_bernasconiDeg4Monomials h4 hRN).trans (Nat.mul_le_mul_left 216 hle)

/-- **Proposition 9**:
For $3 \le R \le N$, the numbers of degree-$4$ monomials and total monomials of
$f^{\text{bern}}_{N,R}$, its monomial linearization complexity
$\mathrm{lc}_{\mathcal{M}}(f^{\text{bern}}_{N,R})$, and the numbers of variables and constraints
in `\eqref{ip_bernasconi_standard}` all satisfy explicit $\Theta(N R^2)$ bounds. -/
theorem thm_labs_monomials_cubic (N R : ℕ) (hR : 3 ≤ R) (hRN : R ≤ N) :
    (N / 4) * (R / 4) ^ 2 ≤ (bernasconiDeg4Monomials N R).card ∧
      (bernasconiDeg4Monomials N R).card ≤ 2 * N * R ^ 2 ∧
      (bernasconiDeg4Monomials N R).card ≤
        linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) ∧
      N * R ^ 2 ≤ 216 * linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) ∧
      linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) ≤
        (bernasconiAllMonomials N R).card ∧
      N * R ^ 2 ≤ 216 * (bernasconiAllMonomials N R).card ∧
      (bernasconiAllMonomials N R).card ≤ 32 * N * R ^ 2 ∧
      N * R ^ 2 ≤ 216 * standardBernasconiIPNumVars N R ∧
      standardBernasconiIPNumVars N R ≤ 33 * N * R ^ 2 ∧
      N * R ^ 2 ≤ 216 * standardBernasconiIPNumConstraints N R ∧
      standardBernasconiIPNumConstraints N R ≤ 160 * N * R ^ 2 := by
  have h1R : 1 ≤ R := by omega
  have hdeg4_le : (bernasconiDeg4Monomials N R).card ≤
      linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) :=
    card_bernasconiDeg4Monomials_le_linComplexityNat N R
  have hlc_eq : linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) =
      (highDegSupport (bernasconiFn N R)).card :=
    linComplexityNat_monomialFamily_eq (bernasconiFn N R)
  have hlc_lb : N * R ^ 2 ≤
      216 * linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) := by
    rw [hlc_eq]; exact cubic_le_card_highDegSupport_bernasconiFn hR hRN
  have hlc_le_all : linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N R) ≤
      (bernasconiAllMonomials N R).card := by
    rw [hlc_eq]; exact Finset.card_le_card (highDegSupport_bernasconiFn_subset_all N R)
  have hall_le_vars : (bernasconiAllMonomials N R).card ≤ standardBernasconiIPNumVars N R := by
    change (bernasconiAllMonomials N R).card ≤ N + (bernasconiAllMonomials N R).card
    omega
  have hall_le_cons :
      (bernasconiAllMonomials N R).card ≤ standardBernasconiIPNumConstraints N R := by
    change (bernasconiAllMonomials N R).card ≤ ∑ α ∈ bernasconiAllMonomials N R, (monomialDeg α + 1)
    calc
      (bernasconiAllMonomials N R).card = ∑ _α ∈ bernasconiAllMonomials N R, 1 := by simp
      _ ≤ ∑ α ∈ bernasconiAllMonomials N R, (monomialDeg α + 1) :=
        Finset.sum_le_sum fun _ _ ↦ by omega
  refine ⟨card_bernasconiDeg4Monomials_ge hRN, card_bernasconiDeg4Monomials_le N R, hdeg4_le,
    hlc_lb, hlc_le_all, hlc_lb.trans (Nat.mul_le_mul_left 216 hlc_le_all),
    card_bernasconiAllMonomials_le N R,
    hlc_lb.trans (Nat.mul_le_mul_left 216 (hlc_le_all.trans hall_le_vars)),
    standardBernasconiIPNumVars_le h1R,
    hlc_lb.trans (Nat.mul_le_mul_left 216 (hlc_le_all.trans hall_le_cons)),
    standardBernasconiIPNumConstraints_le N R⟩

private lemma isTheta_of_eventually_bounds (f g : ℕ → ℕ) (C₁ C₂ : ℕ)
    (hlb : ∀ᶠ N in Filter.atTop, g N ≤ C₁ * f N)
    (hub : ∀ᶠ N in Filter.atTop, f N ≤ C₂ * g N) :
    (fun N : ℕ ↦ (f N : ℝ)) =Θ[Filter.atTop] fun N : ℕ ↦ (g N : ℝ) := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (C₂ : ℝ) (hub.mono fun N hN ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hN
  · refine Asymptotics.IsBigO.of_bound (C₁ : ℝ) (hlb.mono fun N hN ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hN

/-- **Proposition 9 (`Asymptotics.IsTheta` form, )**:
for any interaction-range schedule $R : \mathbb{N} \to \mathbb{N}$ satisfying
$3 \le R(N) \le N$ eventually, the high-degree support size,
$\mathrm{lc}_{\mathcal{M}}(f^{\text{bern}}_{N,R(N)})$, total monomial count, and standard IP
variable and constraint counts are all $\Theta(N \cdot R(N)^2)$. -/
theorem thm_labs_monomials_cubic_isTheta (R : ℕ → ℕ)
    (hR : ∀ᶠ N in Filter.atTop, 3 ≤ R N ∧ R N ≤ N) :
    ((fun N : ℕ ↦ ((highDegSupport (bernasconiFn N (R N))).card : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * (R N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ (linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N (R N)) : ℝ))
      =Θ[Filter.atTop] fun N : ℕ ↦ (N : ℝ) * (R N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ ((bernasconiAllMonomials N (R N)).card : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * (R N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ (standardBernasconiIPNumVars N (R N) : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * (R N : ℝ) ^ 2) ∧
    ((fun N : ℕ ↦ (standardBernasconiIPNumConstraints N (R N) : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * (R N : ℝ) ^ 2) := by
  have hcast :
      (fun N : ℕ ↦ ((N * (R N) ^ 2 : ℕ) : ℝ)) = fun N : ℕ ↦ (N : ℝ) * (R N : ℝ) ^ 2 := by
    ext N; push_cast; rfl
  rw [← hcast]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isTheta_of_eventually_bounds
      (fun N ↦ (highDegSupport (bernasconiFn N (R N))).card) (fun N ↦ N * (R N) ^ 2) 216 32
      (hR.mono fun N h ↦ cubic_le_card_highDegSupport_bernasconiFn h.1 h.2)
      (Filter.Eventually.of_forall fun N ↦
        (Finset.card_le_card (highDegSupport_bernasconiFn_subset_all N (R N))).trans
          (by simpa [mul_assoc] using card_bernasconiAllMonomials_le N (R N)))
  · exact isTheta_of_eventually_bounds
      (fun N ↦ linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N (R N)))
      (fun N ↦ N * (R N) ^ 2) 216 32
      (hR.mono fun N h ↦ (thm_labs_monomials_cubic N (R N) h.1 h.2).2.2.2.1)
      (hR.mono fun N h ↦
        (thm_labs_monomials_cubic N (R N) h.1 h.2).2.2.2.2.1.trans
          (by simpa [mul_assoc] using card_bernasconiAllMonomials_le N (R N)))
  · exact isTheta_of_eventually_bounds
      (fun N ↦ (bernasconiAllMonomials N (R N)).card) (fun N ↦ N * (R N) ^ 2) 216 32
      (hR.mono fun N h ↦ (thm_labs_monomials_cubic N (R N) h.1 h.2).2.2.2.2.2.1)
      (Filter.Eventually.of_forall fun N ↦ by
        simpa [mul_assoc] using card_bernasconiAllMonomials_le N (R N))
  · exact isTheta_of_eventually_bounds
      (fun N ↦ standardBernasconiIPNumVars N (R N)) (fun N ↦ N * (R N) ^ 2) 216 33
      (hR.mono fun N h ↦ (thm_labs_monomials_cubic N (R N) h.1 h.2).2.2.2.2.2.2.2.1)
      (hR.mono fun N h ↦ by
        simpa [mul_assoc] using standardBernasconiIPNumVars_le (N := N) (by omega : 1 ≤ R N))
  · exact isTheta_of_eventually_bounds
      (fun N ↦ standardBernasconiIPNumConstraints N (R N)) (fun N ↦ N * (R N) ^ 2) 216 160
      (hR.mono fun N h ↦ (thm_labs_monomials_cubic N (R N) h.1 h.2).2.2.2.2.2.2.2.2.2.1)
      (Filter.Eventually.of_forall fun N ↦ by
        simpa [mul_assoc] using standardBernasconiIPNumConstraints_le N (R N))

/-- Specialization of `thm_labs_monomials_cubic_isTheta` to the classical Bernasconi model
$R = \mathrm{id}$, recovering $\Theta(N^3)$. -/
theorem thm_labs_monomials_cubic_isTheta_self :
    ((fun N : ℕ ↦ ((bernasconiDeg4Monomials N N).card : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 3) ∧
    ((fun N : ℕ ↦ ((highDegSupport (bernasconiFn N N)).card : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 3) ∧
    ((fun N : ℕ ↦ (linComplexityNat (monomialFamily (Fin N)) (bernasconiFn N N) : ℝ))
      =Θ[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ 3) ∧
    ((fun N : ℕ ↦ ((bernasconiAllMonomials N N).card : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 3) ∧
    ((fun N : ℕ ↦ (standardBernasconiIPNumVars N N : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 3) ∧
    ((fun N : ℕ ↦ (standardBernasconiIPNumConstraints N N : ℝ)) =Θ[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  have hsched : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ N ∧ N ≤ N :=
    Filter.eventually_atTop.mpr ⟨3, fun _ hN ↦ ⟨hN, le_rfl⟩⟩
  have hmain := thm_labs_monomials_cubic_isTheta id hsched
  have hpow : (fun N : ℕ ↦ (N : ℝ) * (N : ℝ) ^ 2) = fun N : ℕ ↦ (N : ℝ) ^ 3 := by
    ext N; ring
  have hcast : (fun N : ℕ ↦ ((N ^ 3 : ℕ) : ℝ)) = fun N : ℕ ↦ (N : ℝ) ^ 3 := by
    ext N; push_cast; rfl
  have hdeg4 :
      (fun N : ℕ ↦ ((bernasconiDeg4Monomials N N).card : ℝ)) =Θ[Filter.atTop]
        fun N : ℕ ↦ (N : ℝ) ^ 3 := by
    rw [← hcast]
    refine isTheta_of_eventually_bounds
      (fun N ↦ (bernasconiDeg4Monomials N N).card) (fun N ↦ N ^ 3) 216 2
      (Filter.eventually_atTop.mpr ⟨4, fun N hN ↦ by
        rw [show N ^ 3 = N * N ^ 2 by ring]
        exact cubic_le_card_bernasconiDeg4Monomials hN le_rfl⟩)
      (Filter.Eventually.of_forall fun N ↦ by
        rw [show 2 * N ^ 3 = 2 * N * N ^ 2 by ring]
        exact card_bernasconiDeg4Monomials_le N N)
  simp only [id_eq, hpow] at hmain
  exact ⟨hdeg4, hmain⟩

end LowerBounds

/-! ### Case-1 Boundary Counterexamples (`R = 1`, `R = 2`) and Non-Vacuity Witness -/

section BoundaryAndNonvacuity

theorem bernasconiFn_one_eq_zero (N : ℕ) : bernasconiFn N 1 = 0 := by
  ext x; rw [bernasconiFn_def]; simp

theorem card_bernasconiAllMonomials_one (N : ℕ) : (bernasconiAllMonomials N 1).card = 0 := by
  classical
  have hemp : bernasconiAllMonomials N 1 = ∅ := by
    ext α
    rw [mem_bernasconiAllMonomials_iff, bernasconiFn_one_eq_zero]
    have h0 : mobiusCoeff (0 : (Fin N → Bool) → ℝ) α = 0 := by
      change evalCubeLinearEquiv.symm 0 α = 0
      rw [map_zero, Pi.zero_apply]
    simp [h0]
  simp [hemp]

theorem standardBernasconiIPNumConstraints_one (N : ℕ) :
    standardBernasconiIPNumConstraints N 1 = 0 := by
  have hcard := card_bernasconiAllMonomials_one N
  rw [Finset.card_eq_zero] at hcard
  change (∑ α ∈ bernasconiAllMonomials N 1, (monomialDeg α + 1)) = 0
  simp [hcard]

theorem bernasconiFn_two_eq_const {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Bool) :
    bernasconiFn N 2 x = ((N - 1 : ℕ) : ℝ) := by
  rw [bernasconiFn_def]
  have hicoN : Finset.Ico 0 (N + 1 - 2) = Finset.range (N - 1) := by
    rw [show N + 1 - 2 = N - 1 by omega]; exact Nat.Ico_zero_eq_range _
  have hico2 : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hicoN, hico2]
  trans ∑ i ∈ Finset.range (N - 1), (1 : ℝ)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [Finset.sum_singleton, bernasconiLagSum_def]
    have hicoi : Finset.Ico i (i + (2 - 1)) = {i} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hicoi, Finset.sum_singleton, bernasconiPairAt_of_lt (by omega : i + 1 < N), pairCorrFn_sq]
  · simp

private lemma bernasconiAllMonomials_two_eq {N : ℕ} (hN : 2 ≤ N) :
    bernasconiAllMonomials N 2 = {zeroVec (Fin N)} := by
  have hfn : bernasconiFn N 2 = evalCube (constPoly ((N - 1 : ℕ) : ℝ)) := by
    ext x; rw [bernasconiFn_two_eq_const hN x, evalCube_constPoly]
  have hne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext α
  rw [mem_bernasconiAllMonomials_iff, Finset.mem_singleton, hfn, mobiusCoeff_evalCube,
    constPoly_def]
  by_cases h0 : α = zeroVec (Fin N)
  · simp [h0, hne]
  · have hdeg : monomialDeg α ≠ 0 := mt monomialDeg_eq_zero_iff.mp h0
    simp [h0, hdeg]

theorem card_bernasconiAllMonomials_two {N : ℕ} (hN : 2 ≤ N) :
    (bernasconiAllMonomials N 2).card = 1 := by
  rw [bernasconiAllMonomials_two_eq hN, Finset.card_singleton]

theorem standardBernasconiIPNumConstraints_two {N : ℕ} (hN : 2 ≤ N) :
    standardBernasconiIPNumConstraints N 2 = 1 := by
  change (∑ α ∈ bernasconiAllMonomials N 2, (monomialDeg α + 1)) = 1
  rw [bernasconiAllMonomials_two_eq hN, Finset.sum_singleton, monomialDeg_zeroVec]

/-- Case-1 boundary refutation of Proposition 9 for $R \le 2$: no constant $C \in \mathbb{N}$
satisfies $N R^2 \le C \cdot t$ or $N R^2 \le C \cdot \text{cons}$ uniformly over $N \ge 3$ and
$1 \le R \le N$ (failing both at $R = 1$ and at $R = 2$ as $N \to \infty$). -/
theorem not_thm_labs_monomials_cubic_of_R_le_two :
    (¬ ∃ C : ℕ, ∀ N R : ℕ, 3 ≤ N → 1 ≤ R → R ≤ N →
      N * R ^ 2 ≤ C * (bernasconiAllMonomials N R).card) ∧
    (¬ ∃ C : ℕ, ∀ N R : ℕ, 3 ≤ N → 1 ≤ R → R ≤ N →
      N * R ^ 2 ≤ C * standardBernasconiIPNumConstraints N R) ∧
    (¬ ∃ C : ℕ, ∀ N : ℕ, 3 ≤ N →
      N * 2 ^ 2 ≤ C * (bernasconiAllMonomials N 2).card) ∧
    (¬ ∃ C : ℕ, ∀ N : ℕ, 3 ≤ N →
      N * 2 ^ 2 ≤ C * standardBernasconiIPNumConstraints N 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have h := hC 3 1 (by omega) (by omega) (by omega)
    rw [card_bernasconiAllMonomials_one] at h; omega
  · rintro ⟨C, hC⟩
    have h := hC 3 1 (by omega) (by omega) (by omega)
    rw [standardBernasconiIPNumConstraints_one] at h; omega
  · rintro ⟨C, hC⟩
    have h := hC (C + 3) (by omega)
    rw [card_bernasconiAllMonomials_two (by omega)] at h; omega
  · rintro ⟨C, hC⟩
    have h := hC (C + 3) (by omega)
    rw [standardBernasconiIPNumConstraints_two (by omega)] at h; omega

private lemma bernasconiFn_const_false_pos {N R : ℕ} (hR : 2 ≤ R) (hRN : R ≤ N) :
    0 < bernasconiFn N R (fun _ ↦ false) := by
  rw [bernasconiFn_def]
  have h0_mem : (0 : ℕ) ∈ Finset.Ico 0 (N + 1 - R) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 R := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hterm : 1 ≤ (bernasconiLagSum N R 0 1 (fun _ ↦ false)) ^ 2 := by
    rw [bernasconiLagSum_def]
    have hval : (∑ j ∈ Finset.Ico 0 (0 + (R - 1)), bernasconiPairAt N j 1 (fun _ ↦ false)) =
        ((R - 1 : ℕ) : ℝ) := by
      trans ∑ _j ∈ Finset.Ico 0 (0 + (R - 1)), (1 : ℝ)
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.mp hj
        rw [bernasconiPairAt_of_lt (by omega : j + 1 < N), pairCorrFn_def]
        norm_num
      · simp
    rw [hval]
    have hge1 : (1 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R - 1)
    nlinarith
  have hinner : (bernasconiLagSum N R 0 1 (fun _ ↦ false)) ^ 2 ≤
      ∑ d ∈ Finset.Ico 1 R, (bernasconiLagSum N R 0 d (fun _ ↦ false)) ^ 2 :=
    Finset.single_le_sum (f := fun d ↦ (bernasconiLagSum N R 0 d (fun _ ↦ false)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) h1_mem
  have houter : (∑ d ∈ Finset.Ico 1 R, (bernasconiLagSum N R 0 d (fun _ ↦ false)) ^ 2) ≤
      ∑ i ∈ Finset.Ico 0 (N + 1 - R),
        ∑ d ∈ Finset.Ico 1 R, (bernasconiLagSum N R i d (fun _ ↦ false)) ^ 2 :=
    Finset.single_le_sum
      (f := fun i ↦ ∑ d ∈ Finset.Ico 1 R, (bernasconiLagSum N R i d (fun _ ↦ false)) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h0_mem
  linarith

/-- Unconditional non-vacuity witness for Proposition 9 (`thm_labs_monomials_cubic`) and the
standard monomial IP `\eqref{ip_bernasconi_standard}` on `(N, R) = (5, 3)` (Table 1 instance) and
`(N, R) = (8, 8)`. -/
theorem nonvacuity_standard_ip :
    let x₅ : Fin 5 → Bool := fun _ ↦ false
    let z₅ : (Fin 5 → Bool) → ℝ := fun α ↦ monomialFn (BooleanFunction.boolSupport α) x₅
    let x₈ : Fin 8 → Bool := fun _ ↦ false
    let z₈ : (Fin 8 → Bool) → ℝ := fun α ↦ monomialFn (BooleanFunction.boolSupport α) x₈
    StandardBernasconiIPFeasible 5 3 x₅ z₅ ∧ 0 < standardBernasconiIPObj 5 3 z₅ ∧
      0 < linComplexityNat (monomialFamily (Fin 5)) (bernasconiFn 5 3) ∧
      5 * 3 ^ 2 ≤ 216 * (bernasconiAllMonomials 5 3).card ∧
      (bernasconiAllMonomials 5 3).card ≤ 32 * 5 * 3 ^ 2 ∧
      5 * 3 ^ 2 ≤ 216 * standardBernasconiIPNumVars 5 3 ∧
      standardBernasconiIPNumVars 5 3 ≤ 33 * 5 * 3 ^ 2 ∧
      5 * 3 ^ 2 ≤ 216 * standardBernasconiIPNumConstraints 5 3 ∧
      standardBernasconiIPNumConstraints 5 3 ≤ 160 * 5 * 3 ^ 2 ∧
      StandardBernasconiIPFeasible 8 8 x₈ z₈ ∧ 0 < standardBernasconiIPObj 8 8 z₈ ∧
      0 < (bernasconiDeg4Monomials 8 8).card ∧
      (bernasconiDeg4Monomials 8 8).card ≤ 2 * 8 * 8 ^ 2 ∧
      8 * 8 ^ 2 ≤ 216 * standardBernasconiIPNumVars 8 8 ∧
      standardBernasconiIPNumVars 8 8 ≤ 33 * 8 * 8 ^ 2 ∧
      8 * 8 ^ 2 ≤ 216 * standardBernasconiIPNumConstraints 8 8 ∧
      standardBernasconiIPNumConstraints 8 8 ≤ 160 * 8 * 8 ^ 2 := by
  intro x₅ z₅ x₈ z₈
  have h5 := thm_labs_monomials_cubic 5 3 (by omega) (by omega)
  have h8 := thm_labs_monomials_cubic 8 8 (by omega) (by omega)
  have hf5 := standardBernasconiIPFeasible_canonical 5 3 x₅
  have hf8 := standardBernasconiIPFeasible_canonical 8 8 x₈
  have ho5 : 0 < standardBernasconiIPObj 5 3 z₅ := by
    rw [standardBernasconiIPObj_eq_bernasconiFn_of_feasible hf5]
    exact bernasconiFn_const_false_pos (by omega) (by omega)
  have ho8 : 0 < standardBernasconiIPObj 8 8 z₈ := by
    rw [standardBernasconiIPObj_eq_bernasconiFn_of_feasible hf8]
    exact bernasconiFn_const_false_pos (by omega) (by omega)
  exact ⟨hf5, ho5, by omega, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1,
    h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2,
    hf8, ho8, by omega, h8.2.1, h8.2.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2.2.1,
    h8.2.2.2.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2.2.2.2⟩

end BoundaryAndNonvacuity

end Papers.arxiv_2301_06207
