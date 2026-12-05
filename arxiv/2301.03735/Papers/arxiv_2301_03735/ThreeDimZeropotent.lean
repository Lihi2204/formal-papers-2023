module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.ThreeDimAssociativeUnitalCurled
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Zeropotent Algebras

This module formalizes Section 7 of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`):

- **Zeropotent algebras**: `IsZeropotent A` ($x^2 = 0$ for all $x \in A$), anti-commutativity
  ($xy = -yx$), equality of left, right, and two-sided annihilators
  ($\mathrm{Ann}_l(A) = \mathrm{Ann}_r(A) = A_0$), and construction `zeropotentTable S` from the
  $3 \times 3$ structural matrix $S$.
- **Lemma 7.1 (`zeropotent_biAnnihilator_eq_bot_of_rank_ge_two`)**: if $\mathrm{rank}(S) \ge 2$,
  then $A_0 = \{0\}$.
- **Theorem 7.2 (`zeropotent_rank_ge_two_characterization`)**: over a field $K$ with
  $\mathrm{char}\,K \ne 2$, if $\mathrm{rank}(S) \ge 2$, then every weak multiplier of $A$ is a
  scalar multiplication $S_a = a \cdot \mathrm{id}$, so
  $M(A) = M'(A) = LM(A) = LM'(A) = \{S_a \mid a \in K\}$.
- **Complete determination for all 10 classification families**:
  $Z_0, Z_1, Z_2, Z_3, Z_4(a), Z_5, Z_6, Z_7(a), Z_8, Z_9$, including:
  - $Z_0$: zero algebra;
  - $Z_1 \simeq_{na} C_1$ (`z1EquivC1`);
  - $Z_3, Z_4(a), Z_5, Z_6, Z_7(a), Z_8, Z_9$: each has $\mathrm{rank}(S) \ge 2$;
  - $Z_2$: explicit determination of $M'(Z_2)$, $LM'(Z_2)$, $M(Z_2)$, and both matrix forms of
    $LM(Z_2)$, together with `erratum3_z2_f_plus_g_not_weakMultiplier` for the typographical slip
    $K(f+g)$ in place of $K(e+g)$ at `main.tex:1458`.

## Main declarations

- `Papers.arxiv_2301_03735.IsZeropotent`, `Papers.arxiv_2301_03735.antiComm_of_isZeropotent`,
  `Papers.arxiv_2301_03735.leftAnnihilator_eq_rightAnnihilator_of_isZeropotent`
- `Papers.arxiv_2301_03735.zeropotentTable`,
  `Papers.arxiv_2301_03735.zeropotentTable_isZeropotent`
- `Papers.arxiv_2301_03735.zeropotent_biAnnihilator_eq_bot_of_rank_ge_two`,
  `Papers.arxiv_2301_03735.zeropotent_rank_ge_two_characterization`
- `Papers.arxiv_2301_03735.z0Mat`, `Papers.arxiv_2301_03735.z1Mat`,
  `Papers.arxiv_2301_03735.z2Mat`, `Papers.arxiv_2301_03735.z3Mat`,
  `Papers.arxiv_2301_03735.z4Mat`, `Papers.arxiv_2301_03735.z5Mat`,
  `Papers.arxiv_2301_03735.z6Mat`, `Papers.arxiv_2301_03735.z7Mat`,
  `Papers.arxiv_2301_03735.z8Mat`, `Papers.arxiv_2301_03735.z9Mat`
- `Papers.arxiv_2301_03735.z1EquivC1`,
  `Papers.arxiv_2301_03735.z2_isWeakMultiplier_iff`,
  `Papers.arxiv_2301_03735.z2_linearWeakMultiplier_iff_mat3`,
  `Papers.arxiv_2301_03735.z2_isMultiplier_iff`,
  `Papers.arxiv_2301_03735.z2_linearMultiplier_iff_mat3`,
  `Papers.arxiv_2301_03735.erratum3_z2_f_plus_g_not_weakMultiplier`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 7, definition & anti-commutativity: `IsZeropotent`, `antiComm_of_isZeropotent`,
    `leftAnnihilator_eq_rightAnnihilator_of_isZeropotent`, `zeropotentTable`
  - Section 7, Lemma 7.1: `zeropotent_biAnnihilator_eq_bot_of_rank_ge_two`
  - Section 7, Theorem 7.2: `zeropotent_rank_ge_two_characterization`
  - Section 7, families $Z_0, \dots, Z_9$: `z0_isWeakMultiplier`, `z0_isMultiplier_iff`,
    `z1EquivC1`, `z3_rank_ge_two`, `z4_rank_ge_two`, `z5_rank_ge_two`, `z6_rank_ge_two`,
    `z7_rank_ge_two`, `z8_rank_ge_two`, `z9_rank_ge_two`, `z2_isWeakMultiplier_iff`,
    `z2_linearWeakMultiplier_iff_mat3`, `z2_isMultiplier_iff`, `z2_linearMultiplier_iff_mat3`

## Formalization Notes

In Section 7 (`main.tex:1458`), $M'(Z_2)$ is printed as $\{T_a \mid a \in K\} \oplus (K(f+g))^A$
instead of $\{T_a \mid a \in K\} \oplus (K(e+g))^A$ ($A_0 = K(e+g)$ as in line 1451 and lines
1462, 1471; see `erratum3_z2_f_plus_g_not_weakMultiplier` and `README.md#formalization-notes`).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03735

open ThreeDimTable

section GeneralZeropotent

/-- An algebra $A$ is *zeropotent* if $x^2 = 0$ for all $x \in A$. -/
def IsZeropotent (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ x : A, x * x = 0

/-- Every zeropotent ring is anti-commutative: $xy = -yx$ for all $x, y \in A$. -/
theorem antiComm_of_isZeropotent {A : Type*} [NonUnitalNonAssocRing A]
    (hz : IsZeropotent A) (x y : A) : x * y = -(y * x) := by
  have h0 : (x + y) * (x + y) = 0 := hz (x + y)
  rw [add_mul, mul_add, mul_add, hz x, hz y, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- In a zeropotent algebra, $\mathrm{Ann}_l(A) = \mathrm{Ann}_r(A)$. -/
theorem leftAnnihilator_eq_rightAnnihilator_of_isZeropotent {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hz : IsZeropotent A) : leftAnnihilator K A = rightAnnihilator K A := by
  ext a
  simp only [mem_leftAnnihilator, mem_rightAnnihilator]
  constructor
  · intro ha x
    rw [antiComm_of_isZeropotent hz x a, ha x, neg_zero]
  · intro ha x
    rw [antiComm_of_isZeropotent hz a x, ha x, neg_zero]

/-- In a zeropotent algebra, $A_0 = \mathrm{Ann}_l(A)$. -/
theorem biAnnihilator_eq_leftAnnihilator_of_isZeropotent {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hz : IsZeropotent A) : biAnnihilator K A = leftAnnihilator K A := by
  rw [biAnnihilator_def, leftAnnihilator_eq_rightAnnihilator_of_isZeropotent hz, inf_idem]

/-- The 3-dimensional zeropotent algebra table determined by structural matrix $S = (a_{ij})$,
where $\gamma = fg = S_0$, $\beta = ge = S_1$, and $\alpha = ef = S_2$. -/
@[reducible] def zeropotentTable {K : Type*} [CommRing K] (S : Matrix (Fin 3) (Fin 3) K) :
    ThreeDimTable K :=
  ofEntries
    (vec3 0 0 0) (vec3 (S 2 0) (S 2 1) (S 2 2)) (vec3 (-S 1 0) (-S 1 1) (-S 1 2))
    (vec3 (-S 2 0) (-S 2 1) (-S 2 2)) (vec3 0 0 0) (vec3 (S 0 0) (S 0 1) (S 0 2))
    (vec3 (S 1 0) (S 1 1) (S 1 2)) (vec3 (-S 0 0) (-S 0 1) (-S 0 2)) (vec3 0 0 0)

/-- Every algebra defined by `zeropotentTable S` is zeropotent. -/
theorem zeropotentTable_isZeropotent {K : Type*} [CommRing K] (S : Matrix (Fin 3) (Fin 3) K) :
    IsZeropotent (zeropotentTable S).Alg := by
  intro u
  ext <;> simp [zeropotentTable] <;> ring

end GeneralZeropotent

/-! ### Lemma 7.1 and Theorem 7.2: Rank $\ge 2$ rigidity -/

section RankGeTwo

variable {K : Type*} [Field K]

/-- Two rows of a $3 \times 3$ matrix are linearly independent iff no nonzero linear combination
vanishes. -/
private def PairRowsIndep (S : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) : Prop :=
  ∀ c₁ c₂ : K, c₁ • S i + c₂ • S j = 0 → c₁ = 0 ∧ c₂ = 0

private theorem exists_pairRowsIndep_of_rank_ge_two {S : Matrix (Fin 3) (Fin 3) K}
    (hrank : 2 ≤ S.rank) :
    PairRowsIndep S 0 1 ∨ PairRowsIndep S 0 2 ∨ PairRowsIndep S 1 2 := by
  by_contra hnone
  simp only [not_or, PairRowsIndep, not_forall, not_and] at hnone
  rcases hnone with ⟨⟨c01, d01, hrel01, hne01⟩, ⟨c02, d02, hrel02, hne02⟩,
    ⟨c12, d12, hrel12, hne12⟩⟩
  have hrange_eq : LinearMap.range S.transpose.mulVecLin =
      Submodule.span K (Set.range fun i : Fin 3 ↦ S i) := by
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
      Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm v, ?_⟩
      ext k
      simp [Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
    · rintro ⟨f, rfl⟩
      refine ⟨f, ?_⟩
      ext k
      simp [Matrix.mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
  have hfin_single : ∀ v : Fin 3 → K,
      Module.finrank K (Submodule.span K ({v} : Set (Fin 3 → K))) ≤ 1 := fun v ↦
    (finrank_span_le_card ({v} : Set (Fin 3 → K))).trans (by simp)
  have hfin : Module.finrank K (Submodule.span K (Set.range fun i : Fin 3 ↦ S i)) ≤ 1 := by
    by_cases hS0 : S 0 = 0
    · by_cases hS1 : S 1 = 0
      · have hle : Submodule.span K (Set.range fun i : Fin 3 ↦ S i) ≤
            Submodule.span K ({S 2} : Set (Fin 3 → K)) := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [hS0, hS1]
        exact (Submodule.finrank_mono hle).trans (hfin_single (S 2))
      · have h2in : S 2 ∈ Submodule.span K ({S 1} : Set (Fin 3 → K)) := by
          by_cases hd : d12 = 0
          · have hc : c12 ≠ 0 := fun hc0 ↦ hne12 hc0 hd
            rw [hd, zero_smul, add_zero] at hrel12
            exact False.elim (hS1 ((smul_eq_zero.mp hrel12).resolve_left hc))
          · rw [Submodule.mem_span_singleton]
            refine ⟨-c12 / d12, ?_⟩
            have h1 : d12 • S 2 = (-c12) • S 1 := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrel12
            calc (-c12 / d12) • S 1 = d12⁻¹ • ((-c12) • S 1) := by
                  rw [div_eq_inv_mul, mul_smul]
              _ = d12⁻¹ • (d12 • S 2) := by rw [← h1]
              _ = S 2 := inv_smul_smul₀ hd (S 2)
        have hle : Submodule.span K (Set.range fun i : Fin 3 ↦ S i) ≤
            Submodule.span K ({S 1} : Set (Fin 3 → K)) := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          fin_cases i
          · simp [hS0]
          · exact Submodule.subset_span (Set.mem_singleton _)
          · exact h2in
        exact (Submodule.finrank_mono hle).trans (hfin_single (S 1))
    · have h1in : S 1 ∈ Submodule.span K ({S 0} : Set (Fin 3 → K)) := by
        by_cases hd : d01 = 0
        · have hc : c01 ≠ 0 := fun hc0 ↦ hne01 hc0 hd
          rw [hd, zero_smul, add_zero] at hrel01
          exact False.elim (hS0 ((smul_eq_zero.mp hrel01).resolve_left hc))
        · rw [Submodule.mem_span_singleton]
          refine ⟨-c01 / d01, ?_⟩
          have h1 : d01 • S 1 = (-c01) • S 0 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrel01
          calc (-c01 / d01) • S 0 = d01⁻¹ • ((-c01) • S 0) := by
                rw [div_eq_inv_mul, mul_smul]
            _ = d01⁻¹ • (d01 • S 1) := by rw [← h1]
            _ = S 1 := inv_smul_smul₀ hd (S 1)
      have h2in : S 2 ∈ Submodule.span K ({S 0} : Set (Fin 3 → K)) := by
        by_cases hd : d02 = 0
        · have hc : c02 ≠ 0 := fun hc0 ↦ hne02 hc0 hd
          rw [hd, zero_smul, add_zero] at hrel02
          exact False.elim (hS0 ((smul_eq_zero.mp hrel02).resolve_left hc))
        · rw [Submodule.mem_span_singleton]
          refine ⟨-c02 / d02, ?_⟩
          have h1 : d02 • S 2 = (-c02) • S 0 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrel02
          calc (-c02 / d02) • S 0 = d02⁻¹ • ((-c02) • S 0) := by
                rw [div_eq_inv_mul, mul_smul]
            _ = d02⁻¹ • (d02 • S 2) := by rw [← h1]
            _ = S 2 := inv_smul_smul₀ hd (S 2)
      have hle : Submodule.span K (Set.range fun i : Fin 3 ↦ S i) ≤
          Submodule.span K ({S 0} : Set (Fin 3 → K)) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span (Set.mem_singleton _)
        · exact h1in
        · exact h2in
      exact (Submodule.finrank_mono hle).trans (hfin_single (S 0))
  have hrk : S.rank ≤ 1 := by
    rw [← Matrix.rank_transpose, Matrix.rank, hrange_eq]
    exact hfin
  omega

/-- Lemma 7.1: For a 3-dimensional zeropotent algebra $A$ with structural matrix $S$, if
$\mathrm{rank}(S) \ge 2$, then $A_0 = \{0\}$. -/
theorem zeropotent_biAnnihilator_eq_bot_of_rank_ge_two {S : Matrix (Fin 3) (Fin 3) K}
    (hrank : 2 ≤ S.rank) : biAnnihilator K (zeropotentTable S).Alg = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_biAnnihilator_iff_basis] at hx
  rw [Submodule.mem_bot]
  have he := hx.1 0
  have hf := hx.1 1
  have hg := hx.1 2
  have hrel_e : (-x.snd) • S 2 + x.thd • S 1 = 0 := by
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    · have h := congrArg Alg.fst he; simp [zeropotentTable] at h; linear_combination h
    · have h := congrArg Alg.snd he; simp [zeropotentTable] at h; linear_combination h
    · have h := congrArg Alg.thd he; simp [zeropotentTable] at h; linear_combination h
  have hrel_f : x.fst • S 2 + (-x.thd) • S 0 = 0 := by
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    · have h := congrArg Alg.fst hf; simp [zeropotentTable] at h; linear_combination h
    · have h := congrArg Alg.snd hf; simp [zeropotentTable] at h; linear_combination h
    · have h := congrArg Alg.thd hf; simp [zeropotentTable] at h; linear_combination h
  have hrel_g : (-x.fst) • S 1 + x.snd • S 0 = 0 := by
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    · have h := congrArg Alg.fst hg; simp [zeropotentTable] at h; linear_combination h
    · have h := congrArg Alg.snd hg; simp [zeropotentTable] at h; linear_combination h
    · have h := congrArg Alg.thd hg; simp [zeropotentTable] at h; linear_combination h
  rcases exists_pairRowsIndep_of_rank_ge_two hrank with h01 | h02 | h12
  · have hgf := h01 x.snd (-x.fst) (by rw [add_comm]; exact hrel_g)
    have h2 : x.snd = 0 := hgf.1
    have h1 : x.fst = 0 := neg_eq_zero.mp hgf.2
    rw [h2, neg_zero, zero_smul, zero_add] at hrel_e
    have h3 : x.thd = 0 := (h01 0 x.thd (by simpa using hrel_e)).2
    ext <;> simp [h1, h2, h3]
  · have hfg := h02 (-x.thd) x.fst (by rw [add_comm]; exact hrel_f)
    have h3 : x.thd = 0 := neg_eq_zero.mp hfg.1
    have h1 : x.fst = 0 := hfg.2
    rw [h3, zero_smul, add_zero] at hrel_e
    have h2 : x.snd = 0 := neg_eq_zero.mp ((h02 0 (-x.snd) (by simpa using hrel_e)).2)
    ext <;> simp [h1, h2, h3]
  · have heg := h12 x.thd (-x.snd) (by rw [add_comm]; exact hrel_e)
    have h3 : x.thd = 0 := heg.1
    have h2 : x.snd = 0 := neg_eq_zero.mp heg.2
    rw [h2, zero_smul, add_zero] at hrel_g
    have h1 : x.fst = 0 := neg_eq_zero.mp ((h12 (-x.fst) 0 (by simpa using hrel_g)).1)
    ext <;> simp [h1, h2, h3]

/-- Theorem 7.2: Let $A$ be a 3-dimensional zeropotent algebra over a field $K$ with
$\mathrm{char}\,K \ne 2$ and $\mathrm{rank}(S) \ge 2$. Then every weak multiplier of $A$ is a
scalar multiplication $S_a$, so $M(A) = M'(A) = LM(A) = LM'(A) = \{S_a \mid a \in K\}$. -/
theorem zeropotent_rank_ge_two_characterization (h2 : (2 : K) ≠ 0)
    {S : Matrix (Fin 3) (Fin 3) K} (hrank : 2 ≤ S.rank)
    (T : (zeropotentTable S).Alg → (zeropotentTable S).Alg) :
    IsWeakMultiplier T ↔ ∃ a : K, ∀ x : (zeropotentTable S).Alg, T x = a • x := by
  constructor
  · intro hT
    have h0 := zeropotent_biAnnihilator_eq_bot_of_rank_ge_two hrank
    have hlin : IsLinearMap K T := isLinearMap_of_biAnnihilator_eq_bot hT h0
    let Tlin : Module.End K (zeropotentTable S).Alg := hlin.mk' T
    have hw : IsWeakMultiplier Tlin := hT
    rw [isWeakMultiplier_linear_iff_basis_eq] at hw
    let a := (Tlin (zeropotentTable S).e).fst
    let b := (Tlin (zeropotentTable S).f).fst
    let c := (Tlin (zeropotentTable S).g).fst
    let p := (Tlin (zeropotentTable S).e).snd
    let q := (Tlin (zeropotentTable S).f).snd
    let r := (Tlin (zeropotentTable S).g).snd
    let s := (Tlin (zeropotentTable S).e).thd
    let t := (Tlin (zeropotentTable S).f).thd
    let u := (Tlin (zeropotentTable S).g).thd
    have h00 := hw 0 0; have h11 := hw 1 1; have h22 := hw 2 2
    have h01 := hw 0 1; have h02 := hw 0 2; have h12 := hw 1 2
    simp only [zeropotentTable, basisVec_0, basisVec_1, basisVec_2] at h00 h11 h22 h01 h02 h12
    have eq11 : (2 * p) • S 2 + (-2 * s) • S 1 = 0 := by
      ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      · have h := congrArg Alg.fst h00; simp at h; linear_combination h
      · have h := congrArg Alg.snd h00; simp at h; linear_combination h
      · have h := congrArg Alg.thd h00; simp at h; linear_combination h
    have eq22 : (-2 * b) • S 2 + (2 * t) • S 0 = 0 := by
      ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      · have h := congrArg Alg.fst h11; simp at h; linear_combination h
      · have h := congrArg Alg.snd h11; simp at h; linear_combination h
      · have h := congrArg Alg.thd h11; simp at h; linear_combination h
    have eq33 : (2 * c) • S 1 + (-2 * r) • S 0 = 0 := by
      ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      · have h := congrArg Alg.fst h22; simp at h; linear_combination h
      · have h := congrArg Alg.snd h22; simp at h; linear_combination h
      · have h := congrArg Alg.thd h22; simp at h; linear_combination h
    have eq12 : (q - a) • S 2 + (-t) • S 1 + s • S 0 = 0 := by
      ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      · have h := congrArg Alg.fst h01; simp at h; linear_combination h
      · have h := congrArg Alg.snd h01; simp at h; linear_combination h
      · have h := congrArg Alg.thd h01; simp at h; linear_combination h
    have eq13 : r • S 2 + (a - u) • S 1 + (-p) • S 0 = 0 := by
      ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      · have h := congrArg Alg.fst h02; simp at h; linear_combination h
      · have h := congrArg Alg.snd h02; simp at h; linear_combination h
      · have h := congrArg Alg.thd h02; simp at h; linear_combination h
    have eq23 : (-c) • S 2 + b • S 1 + (u - q) • S 0 = 0 := by
      ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      · have h := congrArg Alg.fst h12; simp at h; linear_combination h
      · have h := congrArg Alg.snd h12; simp at h; linear_combination h
      · have h := congrArg Alg.thd h12; simp at h; linear_combination h
    have hcoeff : b = 0 ∧ c = 0 ∧ p = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 ∧ q = a ∧ u = a := by
      rcases exists_pairRowsIndep_of_rank_ge_two hrank with h01i | h02i | h12i
      · have h33' := h01i (-2 * r) (2 * c) (by rw [add_comm]; exact eq33)
        have h2r : (-2 : K) * r = 0 := h33'.1
        have hr0 : r = 0 := (mul_eq_zero.mp (neg_eq_zero.mp
          (by simpa [neg_mul] using h2r))).resolve_left h2
        have hc0 : c = 0 := (mul_eq_zero.mp h33'.2).resolve_left h2
        have eq11' : (2 * p) • S 2 + (-2 * s) • S 1 = 0 := eq11
        have eq22' : (-2 * b) • S 2 + (2 * t) • S 0 = 0 := eq22
        rw [hr0, zero_smul, zero_add] at eq13
        have h13' := h01i (-p) (a - u) (by rw [add_comm]; exact eq13)
        have hp0 : p = 0 := neg_eq_zero.mp h13'.1
        have hau : a = u := sub_eq_zero.mp h13'.2
        rw [hp0, mul_zero, zero_smul, zero_add] at eq11'
        have hs0 : s = 0 := by
          have h01s := h01i 0 (-2 * s) (by simpa using eq11')
          exact (mul_eq_zero.mp (neg_eq_zero.mp
            (by simpa [neg_mul] using h01s.2))).resolve_left h2
        rw [hc0, neg_zero, zero_smul, zero_add] at eq23
        have h23' := h01i (u - q) b (by rw [add_comm]; exact eq23)
        have huq : u = q := sub_eq_zero.mp h23'.1
        have hb0 : b = 0 := h23'.2
        rw [hb0, mul_zero, zero_smul, zero_add] at eq22'
        have ht0 : t = 0 := by
          have h01t := h01i (2 * t) 0 (by simpa using eq22')
          exact (mul_eq_zero.mp h01t.1).resolve_left h2
        exact ⟨hb0, hc0, hp0, hr0, hs0, ht0, hau ▸ huq.symm, hau.symm⟩
      · -- h02i : PairRowsIndep S 0 2
        have h22' := h02i (2 * t) (-2 * b) (by rw [add_comm]; exact eq22)
        have ht0 : t = 0 := (mul_eq_zero.mp h22'.1).resolve_left h2
        have hb0 : b = 0 := (mul_eq_zero.mp (neg_eq_zero.mp
          (by simpa [neg_mul] using h22'.2))).resolve_left h2
        rw [ht0, neg_zero, zero_smul, add_zero] at eq12
        have h12' := h02i s (q - a) (by rw [add_comm]; exact eq12)
        have hs0 : s = 0 := h12'.1
        have hqa : q = a := sub_eq_zero.mp h12'.2
        rw [hs0, mul_zero, zero_smul, add_zero] at eq11
        have hp0 : p = 0 := by
          have h02p := h02i 0 (2 * p) (by simpa using eq11)
          exact (mul_eq_zero.mp h02p.2).resolve_left h2
        rw [hb0, zero_smul, add_zero] at eq23
        have h23' := h02i (u - q) (-c) (by rw [add_comm]; exact eq23)
        have huq : u = q := sub_eq_zero.mp h23'.1
        have hc0 : c = 0 := neg_eq_zero.mp h23'.2
        rw [hc0, mul_zero, zero_smul, zero_add] at eq33
        have hr0 : r = 0 := by
          have h02r := h02i (-2 * r) 0 (by simpa using eq33)
          exact (mul_eq_zero.mp (neg_eq_zero.mp
            (by simpa [neg_mul] using h02r.1))).resolve_left h2
        exact ⟨hb0, hc0, hp0, hr0, hs0, ht0, hqa, huq.trans hqa⟩
      · -- h12i : PairRowsIndep S 1 2
        have h11' := h12i (-2 * s) (2 * p) (by rw [add_comm]; exact eq11)
        have hs0 : s = 0 := (mul_eq_zero.mp (neg_eq_zero.mp
          (by simpa [neg_mul] using h11'.1))).resolve_left h2
        have hp0 : p = 0 := (mul_eq_zero.mp h11'.2).resolve_left h2
        rw [hp0, neg_zero, zero_smul, add_zero] at eq13
        have h13' := h12i (a - u) r (by rw [add_comm]; exact eq13)
        have hau : a = u := sub_eq_zero.mp h13'.1
        have hr0 : r = 0 := h13'.2
        rw [hr0, mul_zero, zero_smul, add_zero] at eq33
        have hc0 : c = 0 := by
          have h12c := h12i (2 * c) 0 (by simpa using eq33)
          exact (mul_eq_zero.mp h12c.1).resolve_left h2
        rw [hs0, zero_smul, add_zero] at eq12
        have h12' := h12i (-t) (q - a) (by rw [add_comm]; exact eq12)
        have ht0 : t = 0 := neg_eq_zero.mp h12'.1
        have hqa : q = a := sub_eq_zero.mp h12'.2
        rw [ht0, mul_zero, zero_smul, add_zero] at eq22
        have hb0 : b = 0 := by
          have h12b := h12i 0 (-2 * b) (by simpa using eq22)
          exact (mul_eq_zero.mp (neg_eq_zero.mp
            (by simpa [neg_mul] using h12b.2))).resolve_left h2
        exact ⟨hb0, hc0, hp0, hr0, hs0, ht0, hqa, hau.symm⟩
    rcases hcoeff with ⟨hb0, hc0, hp0, hr0, hs0, ht0, hqa, hua⟩
    refine ⟨a, fun x ↦ ?_⟩
    change Tlin x = a • x
    rw [linear_apply_eq (zeropotentTable S) Tlin x]
    ext
    · simp only [add_fst, smul_fst]
      rw [show (Tlin (zeropotentTable S).e).fst = a from rfl,
        show (Tlin (zeropotentTable S).f).fst = b from rfl,
        show (Tlin (zeropotentTable S).g).fst = c from rfl, hb0, hc0]
      ring
    · simp only [add_snd, smul_snd]
      rw [show (Tlin (zeropotentTable S).e).snd = p from rfl,
        show (Tlin (zeropotentTable S).f).snd = q from rfl,
        show (Tlin (zeropotentTable S).g).snd = r from rfl, hp0, hr0, hqa]
      ring
    · simp only [add_thd, smul_thd]
      rw [show (Tlin (zeropotentTable S).e).thd = s from rfl,
        show (Tlin (zeropotentTable S).f).thd = t from rfl,
        show (Tlin (zeropotentTable S).g).thd = u from rfl, hs0, ht0, hua]
      ring
  · rintro ⟨a, ha⟩
    have heq : T = fun x ↦ a • x := funext ha
    rw [heq]
    exact (isMultiplier_smul_id a).isWeakMultiplier

/-- Theorem 7.2 (multipliers): Under the same hypotheses, $T$ is a multiplier iff $T = S_a$ for
some $a \in K$. -/
theorem zeropotent_rank_ge_two_isMultiplier_iff (h2 : (2 : K) ≠ 0)
    {S : Matrix (Fin 3) (Fin 3) K} (hrank : 2 ≤ S.rank)
    (T : (zeropotentTable S).Alg → (zeropotentTable S).Alg) :
    IsMultiplier T ↔ ∃ a : K, ∀ x : (zeropotentTable S).Alg, T x = a • x := by
  constructor
  · intro hT; exact (zeropotent_rank_ge_two_characterization h2 hrank T).mp hT.isWeakMultiplier
  · rintro ⟨a, ha⟩
    have heq : T = fun x ↦ a • x := funext ha
    rw [heq]
    exact isMultiplier_smul_id a

end RankGeTwo

/-! ### The 10 classification families $Z_0, Z_1, Z_2, Z_3, Z_4(a), Z_5, Z_6, Z_7(a), Z_8, Z_9$ -/

section ZeropotentMul

variable {K : Type*} [CommRing K]

/-- Multiplication formulas for `zeropotentTable S`. -/
private theorem zeropotentTable_mul_fst {S : Matrix (Fin 3) (Fin 3) K}
    (u v : (zeropotentTable S).Alg) :
    (u * v).fst = (u.fst * v.snd - u.snd * v.fst) * S 2 0 +
      (u.snd * v.thd - u.thd * v.snd) * S 0 0 +
      (u.thd * v.fst - u.fst * v.thd) * S 1 0 := by
  simp [zeropotentTable]; ring

private theorem zeropotentTable_mul_snd {S : Matrix (Fin 3) (Fin 3) K}
    (u v : (zeropotentTable S).Alg) :
    (u * v).snd = (u.fst * v.snd - u.snd * v.fst) * S 2 1 +
      (u.snd * v.thd - u.thd * v.snd) * S 0 1 +
      (u.thd * v.fst - u.fst * v.thd) * S 1 1 := by
  simp [zeropotentTable]; ring

private theorem zeropotentTable_mul_thd {S : Matrix (Fin 3) (Fin 3) K}
    (u v : (zeropotentTable S).Alg) :
    (u * v).thd = (u.fst * v.snd - u.snd * v.fst) * S 2 2 +
      (u.snd * v.thd - u.thd * v.snd) * S 0 2 +
      (u.thd * v.fst - u.fst * v.thd) * S 1 2 := by
  simp [zeropotentTable]; ring

end ZeropotentMul

section TenFamilies

variable (K : Type*) [CommRing K]

/-- Structural matrix of $Z_0$. -/
def z0Mat : Matrix (Fin 3) (Fin 3) K := mat3 0 0 0 0 0 0 0 0 0
/-- Structural matrix of $Z_1$. -/
def z1Mat : Matrix (Fin 3) (Fin 3) K := mat3 0 0 0 0 0 0 0 0 1
/-- Structural matrix of $Z_2$. -/
def z2Mat : Matrix (Fin 3) (Fin 3) K := mat3 0 0 1 0 0 0 0 0 1
/-- Structural matrix of $Z_3$. -/
def z3Mat : Matrix (Fin 3) (Fin 3) K := mat3 0 1 0 (-1) 0 0 0 0 0
/-- Structural matrix of $Z_4(a)$. -/
def z4Mat (a : K) : Matrix (Fin 3) (Fin 3) K := mat3 0 0 0 0 1 a 0 0 1
/-- Structural matrix of $Z_5$. -/
def z5Mat : Matrix (Fin 3) (Fin 3) K := mat3 0 1 0 0 0 0 0 0 1
/-- Structural matrix of $Z_6$. -/
def z6Mat : Matrix (Fin 3) (Fin 3) K := mat3 0 1 1 0 0 1 0 0 1
/-- Structural matrix of $Z_7(a)$. -/
def z7Mat (a : K) : Matrix (Fin 3) (Fin 3) K := mat3 1 a 0 0 1 0 0 0 1
/-- Structural matrix of $Z_8$. -/
def z8Mat : Matrix (Fin 3) (Fin 3) K := mat3 1 2 2 0 1 2 0 0 1
/-- Structural matrix of $Z_9$. -/
def z9Mat : Matrix (Fin 3) (Fin 3) K := mat3 1 3 3 0 1 3 0 0 1

/-- $Z_1$ is isomorphic to the 3-dimensional associative algebra $C_1$ via $(x,y,z) \mapsto
(z,x,y)$. -/
def z1EquivC1 : (zeropotentTable (z1Mat K)).Alg ≃ₙₐ[K] (c1Table K).Alg where
  toFun u := ⟨u.thd, u.fst, u.snd⟩
  invFun v := ⟨v.snd, v.thd, v.fst⟩
  left_inv u := by cases u; rfl
  right_inv v := by cases v; rfl
  map_mul' u v := by
    ext
    · have h := zeropotentTable_mul_thd (S := z1Mat K) u v
      simp only [z1Mat, mat3_2_2, mat3_0_2, mat3_1_2, mul_one, mul_zero, add_zero] at h
      rw [c1Table_mul_fst]
      exact h
    · have h := zeropotentTable_mul_fst (S := z1Mat K) u v
      simp only [z1Mat, mat3_2_0, mat3_0_0, mat3_1_0, mul_zero, add_zero] at h
      rw [c1Table_mul_snd]
      exact h
    · have h := zeropotentTable_mul_snd (S := z1Mat K) u v
      simp only [z1Mat, mat3_2_1, mat3_0_1, mat3_1_1, mul_zero, add_zero] at h
      rw [c1Table_mul_thd]
      exact h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem z1EquivC1_apply (u : (zeropotentTable (z1Mat K)).Alg) :
    z1EquivC1 K u = ⟨u.thd, u.fst, u.snd⟩ := rfl

@[simp, grind =]
theorem z1EquivC1_symm_apply (v : (c1Table K).Alg) :
    (z1EquivC1 K).symm v = ⟨v.snd, v.thd, v.fst⟩ := rfl

end TenFamilies

section RankFamiliesField

variable {K : Type*} [Field K]

private theorem rank_ge_two_of_pairRowsIndep {S : Matrix (Fin 3) (Fin 3) K} {i j : Fin 3}
    (hli : PairRowsIndep S i j) : 2 ≤ S.rank := by
  have hli' : LinearIndependent K ![S i, S j] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := hli (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    intro k; fin_cases k
    · exact h01.1
    · exact h01.2
  have hspan : Submodule.span K (Set.range ![S i, S j]) ≤
      LinearMap.range S.transpose.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · refine ⟨Pi.single i 1, ?_⟩
      ext m; simp
    · refine ⟨Pi.single j 1, ?_⟩
      ext m; simp
  have hfin : 2 ≤ Module.finrank K (Submodule.span K (Set.range ![S i, S j])) := by
    rw [finrank_span_eq_card hli', Fintype.card_fin]
  rw [← Matrix.rank_transpose, Matrix.rank]
  exact hfin.trans (Submodule.finrank_mono hspan)

theorem z3_rank_ge_two : 2 ≤ (z3Mat K).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 0) (j := 1) fun c₁ c₂ h ↦ ?_
  have h0 : c₂ = 0 := neg_eq_zero.mp (by simpa [z3Mat] using congrFun h 0)
  have h1 : c₁ = 0 := by simpa [z3Mat] using congrFun h 1
  exact ⟨h1, h0⟩

theorem z4_rank_ge_two (a : K) : 2 ≤ (z4Mat K a).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 1) (j := 2) fun c₁ c₂ h ↦ ?_
  have h1 : c₁ = 0 := by simpa [z4Mat] using congrFun h 1
  have h2 : c₁ * a + c₂ = 0 := by simpa [z4Mat] using congrFun h 2
  exact ⟨h1, by linear_combination h2 - a * h1⟩

theorem z5_rank_ge_two : 2 ≤ (z5Mat K).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 0) (j := 2) fun c₁ c₂ h ↦ ?_
  have h1 : c₁ = 0 := by simpa [z5Mat] using congrFun h 1
  have h2 : c₂ = 0 := by simpa [z5Mat] using congrFun h 2
  exact ⟨h1, h2⟩

theorem z6_rank_ge_two : 2 ≤ (z6Mat K).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 0) (j := 2) fun c₁ c₂ h ↦ ?_
  have h1 : c₁ = 0 := by simpa [z6Mat] using congrFun h 1
  have h2 : c₁ + c₂ = 0 := by simpa [z6Mat] using congrFun h 2
  exact ⟨h1, by linear_combination h2 - h1⟩

theorem z7_rank_ge_two (a : K) : 2 ≤ (z7Mat K a).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 0) (j := 1) fun c₁ c₂ h ↦ ?_
  have h0 : c₁ = 0 := by simpa [z7Mat] using congrFun h 0
  have h1 : c₁ * a + c₂ = 0 := by simpa [z7Mat] using congrFun h 1
  exact ⟨h0, by linear_combination h1 - a * h0⟩

theorem z8_rank_ge_two : 2 ≤ (z8Mat K).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 0) (j := 1) fun c₁ c₂ h ↦ ?_
  have h0 : c₁ = 0 := by simpa [z8Mat] using congrFun h 0
  have h1 : c₁ * 2 + c₂ = 0 := by simpa [z8Mat] using congrFun h 1
  exact ⟨h0, by linear_combination h1 - 2 * h0⟩

theorem z9_rank_ge_two : 2 ≤ (z9Mat K).rank := by
  refine rank_ge_two_of_pairRowsIndep (i := 0) (j := 1) fun c₁ c₂ h ↦ ?_
  have h0 : c₁ = 0 := by simpa [z9Mat] using congrFun h 0
  have h1 : c₁ * 3 + c₂ = 0 := by simpa [z9Mat] using congrFun h 1
  exact ⟨h0, by linear_combination h1 - 3 * h0⟩

end RankFamiliesField

/-! ### Detailed determination for $Z_2$ (and Erratum 3) -/

section CaseZ2

variable {K : Type*} [CommRing K]

private theorem z2_mul_fst (u v : (zeropotentTable (z2Mat K)).Alg) : (u * v).fst = 0 := by
  simpa [z2Mat] using zeropotentTable_mul_fst (S := z2Mat K) u v

private theorem z2_mul_snd (u v : (zeropotentTable (z2Mat K)).Alg) : (u * v).snd = 0 := by
  simpa [z2Mat] using zeropotentTable_mul_snd (S := z2Mat K) u v

private theorem z2_mul_thd (u v : (zeropotentTable (z2Mat K)).Alg) :
    (u * v).thd = u.fst * v.snd - u.snd * v.fst + u.snd * v.thd - u.thd * v.snd := by
  have h := zeropotentTable_mul_thd (S := z2Mat K) u v
  simp only [z2Mat, mat3_2_2, mat3_0_2, mat3_1_2, mul_one, mul_zero, add_zero] at h
  linear_combination h

/-- Section 7 ($Z_2$): $A_0 = K(e + g)$. -/
theorem z2_mem_biAnnihilator_iff (x : (zeropotentTable (z2Mat K)).Alg) :
    x ∈ biAnnihilator K (zeropotentTable (z2Mat K)).Alg ↔ x.snd = 0 ∧ x.fst = x.thd := by
  rw [mem_biAnnihilator_iff_basis]
  constructor
  · rintro ⟨hl, _⟩
    have h0 : -x.snd = 0 := by
      have h := congrArg Alg.thd (hl 0)
      rw [basisVec_0, z2_mul_thd] at h
      simp only [e_fst, e_snd, e_thd, zero_thd, mul_zero, mul_one, sub_zero, add_zero,
        zero_sub] at h
      exact h
    have h1 : x.fst - x.thd = 0 := by
      have h := congrArg Alg.thd (hl 1)
      rw [basisVec_1, z2_mul_thd] at h
      simp only [f_fst, f_snd, f_thd, zero_thd, mul_one, mul_zero, sub_zero, add_zero] at h
      exact h
    exact ⟨neg_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  · rintro ⟨hs, hft⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, basisVec_0, basisVec_1,
        basisVec_2] <;> ext
    · exact z2_mul_fst _ _
    · exact z2_mul_snd _ _
    · rw [z2_mul_thd]; simp [hs, hft]
    · exact z2_mul_fst _ _
    · exact z2_mul_snd _ _
    · rw [z2_mul_thd]; simp [hs, hft]
    · exact z2_mul_fst _ _
    · exact z2_mul_snd _ _
    · rw [z2_mul_thd]; simp [hs, hft]
    · exact z2_mul_fst _ _
    · exact z2_mul_snd _ _
    · rw [z2_mul_thd]; simp [hs, hft]
    · exact z2_mul_fst _ _
    · exact z2_mul_snd _ _
    · rw [z2_mul_thd]; simp [hs, hft]
    · exact z2_mul_fst _ _
    · exact z2_mul_snd _ _
    · rw [z2_mul_thd]; simp [hs, hft]

/-- Section 7 ($Z_2$, repaired):
$M'(Z_2) = \{T_a \mid a \in K\} \oplus (K(e+g))^A$. -/
theorem z2_isWeakMultiplier_iff (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : (zeropotentTable (z2Mat K)).Alg → (zeropotentTable (z2Mat K)).Alg) :
    IsWeakMultiplier T ↔
      ∃ (a : K) (R : (zeropotentTable (z2Mat K)).Alg → K),
        ∀ u : (zeropotentTable (z2Mat K)).Alg,
          T u = (zeropotentTable (z2Mat K)).mkVec
            (a * u.fst - a * u.thd + R u) (a * u.snd) (R u) := by
  constructor
  · intro hT
    have hp : (T (zeropotentTable (z2Mat K)).e).snd = 0 := by
      have h := congrArg Alg.thd (hT (zeropotentTable (z2Mat K)).e (zeropotentTable (z2Mat K)).e)
      rw [z2_mul_thd, z2_mul_thd] at h
      simp only [e_fst, e_snd, e_thd, one_mul, zero_mul, sub_zero, add_zero] at h
      exact h2 _ (by linear_combination h)
    have hb_eq_t : (T (zeropotentTable (z2Mat K)).f).fst =
        (T (zeropotentTable (z2Mat K)).f).thd := by
      have h := congrArg Alg.thd (hT (zeropotentTable (z2Mat K)).f (zeropotentTable (z2Mat K)).f)
      rw [z2_mul_thd, z2_mul_thd] at h
      simp only [f_fst, f_snd, f_thd, zero_mul, sub_zero, zero_sub, mul_one] at h
      exact sub_eq_zero.mp (h2 _ (by linear_combination -h))
    have ha_eq : (T (zeropotentTable (z2Mat K)).f).snd =
        (T (zeropotentTable (z2Mat K)).e).fst - (T (zeropotentTable (z2Mat K)).e).thd := by
      have h := congrArg Alg.thd (hT (zeropotentTable (z2Mat K)).e (zeropotentTable (z2Mat K)).f)
      rw [z2_mul_thd, z2_mul_thd] at h
      simp only [e_fst, e_snd, e_thd, f_fst, f_snd, f_thd, one_mul, zero_mul, sub_zero,
        add_zero, mul_one] at h
      linear_combination h
    let a : K := (T (zeropotentTable (z2Mat K)).f).snd
    refine ⟨a, fun u ↦ (T u).thd, fun u ↦ ?_⟩
    have heu : (T u).snd = ((T (zeropotentTable (z2Mat K)).e).fst -
        (T (zeropotentTable (z2Mat K)).e).thd) * u.snd := by
      have h := congrArg Alg.thd (hT (zeropotentTable (z2Mat K)).e u)
      rw [z2_mul_thd, z2_mul_thd] at h
      simp only [e_fst, e_snd, e_thd, hp, one_mul, zero_mul, sub_zero, add_zero] at h
      linear_combination h
    have hfu : -(T u).fst + (T u).thd =
        (T (zeropotentTable (z2Mat K)).f).fst * u.snd - a * u.fst + a * u.thd -
          (T (zeropotentTable (z2Mat K)).f).thd * u.snd := by
      have h := congrArg Alg.thd (hT (zeropotentTable (z2Mat K)).f u)
      rw [z2_mul_thd, z2_mul_thd] at h
      simp only [f_fst, f_snd, f_thd, zero_mul, sub_zero] at h
      change _ = _ at h
      linear_combination h
    ext
    · simp only [mkVec_fst]
      linear_combination -hfu - hb_eq_t * u.snd
    · simp only [mkVec_snd, a]
      linear_combination heu - ha_eq * u.snd
    · rfl
  · rintro ⟨a, R, hT⟩ x y
    rw [hT x, hT y]
    ext
    · rw [z2_mul_fst, z2_mul_fst]
    · rw [z2_mul_snd, z2_mul_snd]
    · rw [z2_mul_thd, z2_mul_thd]
      simp only [mkVec_fst, mkVec_snd, mkVec_thd]
      ring

/-- Section 7 ($Z_2$):
$LM'(Z_2) = \{\mathrm{mat3}\ (a+s)\ t\ (-a+u)\ 0\ a\ 0\ s\ t\ u \mid a,s,t,u \in K\}$. -/
theorem z2_linearWeakMultiplier_iff_mat3 (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : Module.End K (zeropotentTable (z2Mat K)).Alg) :
    IsWeakMultiplier T ↔
      ∃ a s t u : K,
        matOfLinear (zeropotentTable (z2Mat K)) T = mat3 (a + s) t (-a + u) 0 a 0 s t u := by
  rw [z2_isWeakMultiplier_iff h2]
  constructor
  · rintro ⟨a, R, hT⟩
    refine ⟨a, R (zeropotentTable (z2Mat K)).e, R (zeropotentTable (z2Mat K)).f,
      R (zeropotentTable (z2Mat K)).g, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hT] <;> ext <;> simp
  · rintro ⟨a, s, t, u, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨a, fun v ↦ s * v.fst + t * v.snd + u * v.thd, fun v ↦ ?_⟩
    rw [linear_apply_eq (zeropotentTable (z2Mat K)) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Section 7 ($Z_2$):
$M(Z_2) = \{S_a \mid a \in K\} \oplus \{R \in (K(e+g))^A \mid R(Kg) = \{0\}\}$. -/
theorem z2_isMultiplier_iff (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : (zeropotentTable (z2Mat K)).Alg → (zeropotentTable (z2Mat K)).Alg) :
    IsMultiplier T ↔
      ∃ (a : K) (R : (zeropotentTable (z2Mat K)).Alg → K),
        (∀ x : K, R ((zeropotentTable (z2Mat K)).mkVec 0 0 x) = 0) ∧
          ∀ u : (zeropotentTable (z2Mat K)).Alg,
            T u = a • u + (zeropotentTable (z2Mat K)).mkVec (R u) 0 (R u) := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul, z2_isWeakMultiplier_iff h2]
  constructor
  · rintro ⟨⟨a, R, hT⟩, hmul⟩
    refine ⟨a, fun u ↦ R u - a * u.thd, fun x ↦ ?_, fun u ↦ ?_⟩
    · have hm := congrArg Alg.thd
        (hmul (x • (zeropotentTable (z2Mat K)).e) (zeropotentTable (z2Mat K)).f)
      have hprod : ((x • (zeropotentTable (z2Mat K)).e) * (zeropotentTable (z2Mat K)).f) =
          (zeropotentTable (z2Mat K)).mkVec 0 0 x := by
        ext
        · exact z2_mul_fst _ _
        · exact z2_mul_snd _ _
        · rw [z2_mul_thd]; simp
      rw [hprod, hT, hT] at hm
      rw [z2_mul_thd] at hm
      simp only [mkVec_thd, mkVec_fst, mkVec_snd, smul_fst, smul_snd, smul_thd, e_fst, e_snd,
        e_thd, f_fst, f_snd, f_thd, mul_one, mul_zero, sub_zero, zero_mul, add_zero] at hm
      simp only [mkVec_thd]
      linear_combination hm
    · rw [hT u]
      ext
      · simp; ring
      · simp
      · simp
  · rintro ⟨a, R, hR0, hT⟩
    refine ⟨⟨a, fun u ↦ a * u.thd + R u, fun u ↦ ?_⟩, fun x y ↦ ?_⟩
    · rw [hT u]
      ext
      · simp; ring
      · simp
      · simp
    · have hxy : x * y = (zeropotentTable (z2Mat K)).mkVec 0 0
          (x.fst * y.snd - x.snd * y.fst + x.snd * y.thd - x.thd * y.snd) := by
        ext
        · exact z2_mul_fst x y
        · exact z2_mul_snd x y
        · exact z2_mul_thd x y
      rw [hxy, hT ((zeropotentTable (z2Mat K)).mkVec 0 0 _), hR0, hT y]
      ext
      · rw [z2_mul_fst]; simp
      · rw [z2_mul_snd]; simp
      · rw [z2_mul_thd]; simp; ring

/-- Section 7 ($Z_2$):
$LM(Z_2) = \{\mathrm{mat3}\ (a+s)\ t\ 0\ 0\ a\ 0\ s\ t\ a\} =
\{\mathrm{mat3}\ a\ b\ 0\ 0\ c\ 0\ (a-c)\ b\ c\}$. -/
theorem z2_linearMultiplier_iff_mat3 (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0)
    (T : Module.End K (zeropotentTable (z2Mat K)).Alg) :
    IsMultiplier T ↔
      ∃ a b c : K,
        matOfLinear (zeropotentTable (z2Mat K)) T = mat3 a b 0 0 c 0 (a - c) b c := by
  rw [z2_isMultiplier_iff h2]
  constructor
  · rintro ⟨c, R, hR0, hT⟩
    refine ⟨c + R (zeropotentTable (z2Mat K)).e, R (zeropotentTable (z2Mat K)).f, c, ?_⟩
    rw [matOfLinear_eq_mat3_iff]
    have hRg : R (zeropotentTable (z2Mat K)).g = 0 := hR0 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hT (zeropotentTable (z2Mat K)).e]; ext <;> simp
    · rw [hT (zeropotentTable (z2Mat K)).f]; ext <;> simp
    · rw [hT (zeropotentTable (z2Mat K)).g, hRg]; ext <;> simp
  · rintro ⟨a, b, c, hmat⟩
    rw [matOfLinear_eq_mat3_iff] at hmat
    rcases hmat with ⟨he, hf, hg⟩
    refine ⟨c, fun v ↦ (a - c) * v.fst + b * v.snd, fun x ↦ by simp, fun v ↦ ?_⟩
    rw [linear_apply_eq (zeropotentTable (z2Mat K)) T v, he, hf, hg]
    ext <;> simp <;> ring

/-- Erratum 3 (Section 7, `main.tex:1458`): Over any ring $K$ with $2 \ne 0$, the map
$u \mapsto u_1 (f + g)$ taking values in $K(f+g)$ is not a weak multiplier of $Z_2$, whereas
$u \mapsto u_1 (e + g)$ taking values in $A_0 = K(e+g)$ is. -/
theorem erratum3_z2_f_plus_g_not_weakMultiplier (h2 : (2 : K) ≠ 0) :
    ¬ IsWeakMultiplier
        (fun u : (zeropotentTable (z2Mat K)).Alg ↦
          u.fst • ((zeropotentTable (z2Mat K)).f + (zeropotentTable (z2Mat K)).g)) ∧
      IsWeakMultiplier
        (fun u : (zeropotentTable (z2Mat K)).Alg ↦
          u.fst • ((zeropotentTable (z2Mat K)).e + (zeropotentTable (z2Mat K)).g)) := by
  refine ⟨fun hw ↦ ?_, fun x y ↦ ?_⟩
  · have h := congrArg Alg.thd
      (hw (zeropotentTable (z2Mat K)).e (zeropotentTable (z2Mat K)).e)
    rw [z2_mul_thd, z2_mul_thd] at h
    simp only [e_fst, e_snd, e_thd, smul_fst, smul_snd, smul_thd, add_fst, add_snd, add_thd,
      f_fst, f_snd, f_thd, g_fst, g_snd, g_thd, mul_one, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub] at h
    exact h2 (by linear_combination h)
  · ext
    · rw [z2_mul_fst, z2_mul_fst]
    · rw [z2_mul_snd, z2_mul_snd]
    · rw [z2_mul_thd, z2_mul_thd]; simp

end CaseZ2

end Papers.arxiv_2301_03735
