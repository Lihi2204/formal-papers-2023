module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2310_03340.CyclicEigenspaces
public import Papers.arxiv_2310_03340.TheoremB
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
public import TauCeti.NumberTheory.LocalField.Unramified.Existence

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic

/-!
# Constant-Rank Skew-Form Decompositions over Finite and $p$-adic Fields

Section 5 (with statements from Sections 1 and 4.2) of Ashish Gupta and Sugata Mandal, *Constant
rank subspaces of alternating bilinear forms from Galois Theory* (`arXiv:2310.03340v1`).

## Main declarations

* `Papers.«arxiv-2310.03340».IsAllMaxRankSkewDecomp`,
  `Papers.«arxiv-2310.03340».finiteField_skewNormWitness_and_ratio_pow`,
  `Papers.«arxiv-2310.03340».finiteField_skewSubspace_decomp_of_le`,
  `Papers.«arxiv-2310.03340».finiteField_skewSubspace_decomp_of_gt_of_odd_part_eq_one`
* `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_pow_iff_remark`,
  `Papers.«arxiv-2310.03340».exists_degenerate_and_nondegenerate_on_eigenspaceNeg`
* `Papers.«arxiv-2310.03340».padicUnramifiedExt_skewSubspace_decomp`,
  `Papers.«arxiv-2310.03340».exists_cyclic_padic_skewSubspace_decomp`
* `Papers.«arxiv-2310.03340».not_isSquare_neg_one_two_neg_two_padicTwo`,
  `Papers.«arxiv-2310.03340».irreducible_X_pow_four_add_one_padicTwo`,
  `Papers.«arxiv-2310.03340».not_exists_sq_add_sq_eq_neg_one_padicTwo`,
  `Papers.«arxiv-2310.03340».not_isSquare_neg_one_of_cyclic_four_dvd_finrank`,
  `Papers.«arxiv-2310.03340».padicTwo_cyclic_decomp`,
  `Papers.«arxiv-2310.03340».padicTwo_unramifiedExt_decomp`,
  `Papers.«arxiv-2310.03340».exists_cyclic_padicTwo_altSubmodule_decomp`

## Source correspondence

* Section 1 & 5.1 Theorem C (`\label{th for finite field}`, `\eqref{ A1 finite field}`,
  `\eqref{decmpsn finite field2}`): `IsAllMaxRankSkewDecomp`,
  `finiteField_skewNormWitness_and_ratio_pow`, `finiteField_skewSubspace_decomp_of_le`,
  `finiteField_skewSubspace_decomp_of_gt_of_odd_part_eq_one`.
* Section 5.1 Remark (`main.tex:523-547`): `finiteFieldRemarkSubgroup`,
  `exists_generator_finiteFieldRemarkSubgroup`, `mem_eigenspaceNeg_pow_iff_odd`,
  `not_nondegenerate_skewForm_pow_iff_remark`,
  `exists_degenerate_and_nondegenerate_on_eigenspaceNeg`.
* Section 1 & 5.2 Theorem D (`main.tex:218-229`, `550-557`):
  `two_le_of_prime_add_one_eq_pow_two_mul`, `padicUnramifiedExt_skewSubspace_decomp`,
  `exists_cyclic_padic_skewSubspace_decomp`.
* Section 5.2 Remark (`main.tex:558-560`, referencing `\eqref{algebraic dcmpsn Alt L}` and
  `\label{theorem B rema}`): `not_isSquare_neg_one_two_neg_two_padicTwo`,
  `irreducible_X_pow_four_add_one_padicTwo`, `not_exists_sq_add_sq_eq_neg_one_padicTwo`,
  `not_isSquare_neg_one_of_cyclic_four_dvd_finrank`, `padicTwo_cyclic_decomp`,
  `padicTwo_unramifiedExt_decomp`, `exists_cyclic_padicTwo_altSubmodule_decomp`.

-/

public section

namespace Papers.arxiv_2310_03340

/-! ### 1. Finite-Field Arithmetic and Constant-Rank Decompositions -/

section ArithmeticHelpers

/-- If $-1 \notin K^2$, then $(2 : K) \neq 0$, since in characteristic $2$, $-1 = 1^2$. -/
theorem two_ne_zero_of_not_isSquare_neg_one {K : Type*} [Field K] (hnsq : ¬ IsSquare (-1 : K)) :
    (2 : K) ≠ 0 := fun h2 ↦ hnsq ⟨1, by linear_combination -h2⟩

private lemma two_ne_zero_algebra {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hnsq : ¬ IsSquare (-1 : K)) : (2 : L) ≠ 0 := fun h ↦
  two_ne_zero_of_not_isSquare_neg_one hnsq
    ((algebraMap K L).injective (by rw [map_ofNat, h, map_zero]))
private lemma one_ne_neg_one_algebra {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hnsq : ¬ IsSquare (-1 : K)) : (1 : L) ≠ -1 := fun h ↦
  two_ne_zero_algebra (L := L) hnsq (by calc (2 : L) = 1 - (-1) := by ring
    _ = 0 := by rw [← h, sub_self])
private lemma div_pow_two_pos {n α k j : ℕ} (hk : Odd k) (hn : n = 2 ^ α * k) (hj : j ≤ α) :
    0 < n / 2 ^ j := by
  rw [hn, show 2 ^ α = 2 ^ j * 2 ^ (α - j) by rw [← pow_add, Nat.add_sub_of_le hj], mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos two_pos j)]; exact Nat.mul_pos (pow_pos two_pos _) hk.pos
private lemma div_pow_two_eq_two_mul_succ {n α k i : ℕ} (hα : 2 ≤ α) (hn : n = 2 ^ α * k)
    (hi2 : i ≤ α - 1) : n / 2 ^ i = 2 * (n / 2 ^ (i + 1)) := by
  have hp1 : 2 ^ α = 2 ^ i * (2 * 2 ^ (α - (i + 1))) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hp2 : 2 ^ α = 2 ^ (i + 1) * 2 ^ (α - (i + 1)) := by rw [← pow_add]; congr 1; omega
  rw [hn]; conv_lhs => rw [hp1, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos two_pos i)]
  conv_rhs => rw [hp2, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos two_pos (i + 1))]
  ring
private lemma add_one_dvd_pow_two_mul_sub_one {q m : ℕ} (hq : 1 ≤ q) : q + 1 ∣ q ^ (2 * m) - 1 := by
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [hq, hq2]; ring
  refine dvd_trans ⟨q - 1, hfac⟩ ?_
  rw [pow_mul]; have hsub := Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 m; rwa [one_pow] at hsub
private lemma bilinRank_skewForm_eq_sub_two_of_deg {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {α k : ℕ} (hα : 2 ≤ α)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L} (hb0 : b ≠ 0)
    (hdeg : ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L - 2 := by
  have heven : 2 ∣ Module.finrank K L := by
    rw [hn, show 2 ^ α = 2 * 2 ^ (α - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      mul_assoc]; exact dvd_mul_right 2 _
  have hord : orderOf σ = 2 * (Module.finrank K L / 2) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank,
      Nat.mul_div_cancel' heven]
  have hrk := (bilinRank_skewForm_eq_sub_iff_not_nondegenerate σ hord hb0).mpr hdeg
  rwa [Nat.div_div_self heven Module.finrank_pos.ne'] at hrk

/-- Image of a $K$-subspace $S \le L$ in $\mathrm{Alt}_K(L)$ under $b \mapsto f_{b, \sigma}$. -/
noncomputable abbrev skewFormImage (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (S : Submodule K L) : Submodule K (LinearMap.BilinMap.altSubmodule K L K) :=
  S.map (skewFormMap K L σ)

/-- Indexed family $(\mathcal{V}_1, \mathcal{V}_2, \mathcal{E}_1, \dots, \mathcal{E}_{\alpha-1})$
of eigenspace-image submodules inside $A^\sigma$. -/
noncomputable abbrev cyclicSkewSummands (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (α k : ℕ) : Bool ⊕ Finset.Icc 1 (α - 1) → Submodule K (skewSubspace K L σ) :=
  Sum.elim (fun b ↦ (skewFormImage K L σ (cond b (eigenspacePos K L σ k)
      (eigenspaceNeg K L σ k))).comap (skewSubspace K L σ).subtype)
    (fun i ↦ (skewFormImage K L σ
      (eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)))).comap (skewSubspace K L σ).subtype)

/-- Internal decomposition $A^\sigma = \mathcal{V}_1 \oplus \mathcal{V}_2 \oplus
\bigoplus_{i=1}^{\alpha-1} \mathcal{E}_i$ into $n$-subspaces $\mathcal{E}_i$ ($\dim n/2^i$) and
$(n - 2)$-subspaces $\mathcal{V}_1, \mathcal{V}_2$ ($\dim k$). -/
@[expose] def IsAllMaxRankSkewDecomp (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (α k : ℕ) : Prop :=
  let V₁ := skewFormImage K L σ (eigenspacePos K L σ k)
  let V₂ := skewFormImage K L σ (eigenspaceNeg K L σ k)
  DirectSum.IsInternal (cyclicSkewSummands K L σ α k) ∧
  (∀ i : Finset.Icc 1 (α - 1),
    let E := skewFormImage K L σ (eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)))
    Module.finrank K E = Module.finrank K L / 2 ^ (i : ℕ) ∧
      IsConstRankSubspace (Module.finrank K L) E) ∧
  (Module.finrank K V₁ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₁) ∧
  (Module.finrank K V₂ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₂)

/-- Definitional unfolding of `IsAllMaxRankSkewDecomp`. -/
theorem isAllMaxRankSkewDecomp_def (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (α k : ℕ) : IsAllMaxRankSkewDecomp K L σ α k =
      (let V₁ := skewFormImage K L σ (eigenspacePos K L σ k)
       let V₂ := skewFormImage K L σ (eigenspaceNeg K L σ k)
       DirectSum.IsInternal (cyclicSkewSummands K L σ α k) ∧
        (∀ i : Finset.Icc 1 (α - 1),
          let E := skewFormImage K L σ (eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)))
          Module.finrank K E = Module.finrank K L / 2 ^ (i : ℕ) ∧
            IsConstRankSubspace (Module.finrank K L) E) ∧
        (Module.finrank K V₁ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₁) ∧
        (Module.finrank K V₂ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₂)) := rfl

private lemma isAllMaxRankSkewDecomp_of_nondegenerate {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α)
    (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hnd : ∀ i, 1 ≤ i → i ≤ α - 1 → ∀ b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i),
      b ≠ 0 → (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate) :
    IsAllMaxRankSkewDecomp K L σ α k := by
  have hsq : σ ^ 2 ≠ 1 := sq_ne_one_of_finrank_eq_pow_mul hα hk hn hσ
  refine ⟨isInternal_skewSubspace_eigenspace_decomp h2 hα hk hn hσ, fun i ↦ ?_,
    ⟨finrank_map_skewFormMap_eigenspacePos hα hk hn hσ,
      isConstRankSubspace_map_skewFormMap_eigenspacePos hα hk hn hσ⟩,
    ⟨finrank_map_skewFormMap_eigenspaceNeg h2 hα hk hn hσ,
      isConstRankSubspace_map_skewFormMap_eigenspaceNeg hα hk hn hσ⟩⟩
  have hi := Finset.mem_Icc.mp i.2; dsimp
  refine ⟨by rw [skewFormImage, finrank_map_skewFormMap hsq]
             exact finrank_eigenspaceNeg_div_pow_two h2 hα hk hn hσ hi.1 hi.2, ?_⟩
  rw [isConstRankSubspace_finrank_iff_nondegenerate]; rintro f ⟨b, hb_mem, rfl⟩ hf0
  exact hnd i.1 hi.1 hi.2 b hb_mem (by rintro rfl; exact hf0 (map_zero (skewFormMap K L σ)))

/-- Over a finite field $K$ with $-1 \notin K^2$ and $|K| + 1 = 2^a l$ ($l$ odd), $2 \le a$. -/
theorem two_le_of_card_add_one_eq_pow_two_mul {K : Type*} [Field K] [Fintype K]
    (hnsq : ¬ IsSquare (-1 : K)) {a l : ℕ} (hl : Odd l) (hq : Fintype.card K + 1 = 2 ^ a * l) :
    2 ≤ a := by
  have hmod3 : Fintype.card K % 4 = 3 := by
    by_contra hne3; exact hnsq (FiniteField.isSquare_neg_one_iff.mpr hne3)
  have hdiv4 : 4 ∣ Fintype.card K + 1 := by omega
  rw [hq] at hdiv4; obtain ⟨m, rfl⟩ := hl; rcases a with _ | _ | a <;> omega

private lemma forall_mem_zpowers_frobenius (K L : Type*) [Field K] [Fintype K] [Field L]
    [Finite L] [Algebra K L] (τ : L ≃ₐ[K] L) :
    τ ∈ Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K L) := by
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 τ
  exact ⟨(j : ℕ), by simpa using hj⟩
private lemma frobenius_pow_apply (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] (r : ℕ) (x : L) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ r) x = x ^ (Fintype.card K ^ r) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

end ArithmeticHelpers

section FiniteFieldDecompositions

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- **Witness and ratio power identities over finite fields**: for $q = |K|$, $n = 2^\alpha k$
($\alpha \ge 2$, $k$ odd), $i \le \alpha - 1$, and $b \in E_i \setminus \{0\}$, $w_i$ and
$\eta_i = \sigma_f(w_i)/w_i$ satisfy $\sigma_f^2(w_i) = -w_i$, $w_i^{q^2 - 1} = -1$,
$w_i^{2(q^2 - 1)} = 1$, $\eta_i = w_i^{q - 1}$, $\eta_i^{q + 1} = -1$, $\eta_i^{2(q + 1)} = 1$. -/
theorem finiteField_skewNormWitness_and_ratio_pow {α k i : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) (hi2 : i ≤ α - 1) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      (Module.finrank K L / 2 ^ i)) (hb0 : b ≠ 0) :
    let σf := FiniteField.frobeniusAlgEquivOfAlgebraic K L
    let w := skewNormWitness σf (Module.finrank K L / 2 ^ (i + 1)) b; let η := σf w / w
    (σf ^ 2) w = -w ∧ w ^ (Fintype.card K ^ 2 - 1) = -1 ∧
      w ^ (2 * (Fintype.card K ^ 2 - 1)) = 1 ∧ η = w ^ (Fintype.card K - 1) ∧
      η ^ (Fintype.card K + 1) = -1 ∧ η ^ (2 * (Fintype.card K + 1)) = 1 := by
  intro σf w η; have hw0 : w ≠ 0 := skewNormWitness_ne_zero σf _ hb0
  have hb_neg2 : b ∈ eigenspaceNeg K L σf (2 * (Module.finrank K L / 2 ^ (i + 1))) := by
    rwa [← div_pow_two_eq_two_mul_succ hα hn hi2]
  have hsq_w : (σf ^ 2) w = -w :=
    sq_apply_skewNormWitness σf (div_pow_two_pos hk hn (by omega)) hb_neg2
  have hq_ge : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq2_ge : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ hq_ge
  have hw_q2_sub : w ^ (Fintype.card K ^ 2 - 1) = -1 := mul_right_cancel₀ hw0
    (by rw [← pow_succ, Nat.sub_add_cancel hq2_ge, ← frobenius_pow_apply K L 2 w, hsq_w,
      neg_one_mul])
  have hη_eq : η = w ^ (Fintype.card K - 1) := by
    change σf w / w = _; rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, div_eq_iff hw0,
      ← pow_succ, Nat.sub_add_cancel hq_ge]
  have hq2_sub_eq : (Fintype.card K - 1) * (Fintype.card K + 1) = Fintype.card K ^ 2 - 1 := by
    zify [hq_ge, hq2_ge]; ring
  have hη_q1 : η ^ (Fintype.card K + 1) = -1 := by rw [hη_eq, ← pow_mul, hq2_sub_eq, hw_q2_sub]
  exact ⟨hsq_w, hw_q2_sub, by rw [mul_comm, pow_mul, hw_q2_sub, neg_one_sq], hη_eq, hη_q1,
    by rw [mul_comm, pow_mul, hη_q1, neg_one_sq]⟩

/-- For $1 \le i \le \alpha - 1$ with $i \le a$ where $|K| + 1 = 2^a l$ and $-1 \notin K^2$, every
nonzero $b \in E_i$ yields a nondegenerate skew-form $f_{b,\sigma_f}$. -/
theorem nondegenerate_skewForm_finiteField_of_le (hnsq : ¬ IsSquare (-1 : K)) {a l α k i : ℕ}
    (hq : Fintype.card K + 1 = 2 ^ a * l) (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) (hia : i ≤ a) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      (Module.finrank K L / 2 ^ i)) (hb0 : b ≠ 0) :
    (skewForm K L (FiniteField.frobeniusAlgEquivOfAlgebraic K L) b :
      LinearMap.BilinForm K L).Nondegenerate := by
  let σf := FiniteField.frobeniusAlgEquivOfAlgebraic K L; by_contra hdeg
  have hpow := (not_nondegenerate_skewForm_iff_pow_eq_one_of_mem_eigenspaceNeg hα hn
    (forall_mem_zpowers_frobenius K L) hi1 hi2 hb_mem hb0).mp hdeg
  obtain ⟨_, _, _, _, hη_q1, _⟩ := finiteField_skewNormWitness_and_ratio_pow hα hk hn hi2 hb_mem hb0
  let w := skewNormWitness σf (Module.finrank K L / 2 ^ (i + 1)) b; let η := σf w / w
  change η ^ (2 ^ i) = 1 at hpow; change η ^ (Fintype.card K + 1) = -1 at hη_q1
  obtain ⟨m, hm⟩ : 2 ^ i ∣ Fintype.card K + 1 := hq ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hia) l
  exact one_ne_neg_one_algebra hnsq ((by rw [hm, pow_mul, hpow, one_pow] :
    η ^ (Fintype.card K + 1) = 1).symm.trans hη_q1)

/-- When $|K| + 1 = 2^a$ ($l = 1$) and $a + 1 \le i \le \alpha - 1$, every $b \in E_i \setminus
\{0\}$ gives $\eta_i^{2^i} = 1$, so $f_{b,\sigma_f}$ is degenerate of rank $n - 2$. -/
theorem bilinRank_skewForm_finiteField_of_gt_of_eq_one {a α k i : ℕ}
    (hq : Fintype.card K + 1 = 2 ^ a) (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) (hia : a + 1 ≤ i) (hi2 : i ≤ α - 1) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      (Module.finrank K L / 2 ^ i)) (hb0 : b ≠ 0) :
    let σf := FiniteField.frobeniusAlgEquivOfAlgebraic K L
    ¬ (skewForm K L σf b : LinearMap.BilinForm K L).Nondegenerate ∧
      bilinRank (skewForm K L σf b : LinearMap.BilinForm K L) = Module.finrank K L - 2 := by
  intro σf; have hgen := forall_mem_zpowers_frobenius K L
  obtain ⟨_, _, _, _, _, hη_2q1⟩ :=
    finiteField_skewNormWitness_and_ratio_pow hα hk hn hi2 hb_mem hb0
  let w := skewNormWitness σf (Module.finrank K L / 2 ^ (i + 1)) b; let η := σf w / w
  change η ^ (2 * (Fintype.card K + 1)) = 1 at hη_2q1; rw [hq, ← pow_succ'] at hη_2q1
  obtain ⟨m, hm⟩ : 2 ^ (a + 1) ∣ 2 ^ i := Nat.pow_dvd_pow 2 hia
  have hdeg : ¬ (skewForm K L σf b : LinearMap.BilinForm K L).Nondegenerate :=
    (not_nondegenerate_skewForm_iff_pow_eq_one_of_mem_eigenspaceNeg hα hn hgen (by omega) hi2
      hb_mem hb0).mpr (by rw [hm, pow_mul, hη_2q1, one_pow])
  exact ⟨hdeg, bilinRank_skewForm_eq_sub_two_of_deg hα hn hgen hb0 hdeg⟩

/-- **Finite-field constant-rank decomposition for $\alpha \le a + 1$**: when $-1 \notin K^2$,
$|K| + 1 = 2^a l$ ($l$ odd), and $[L : K] = 2^\alpha k$ ($k$ odd, $2 \le \alpha \le a + 1$),
$2 \le a$ and `IsAllMaxRankSkewDecomp K L σf α k` holds for the Frobenius generator $\sigma_f$. -/
theorem finiteField_skewSubspace_decomp_of_le (hnsq : ¬ IsSquare (-1 : K)) {a l α k : ℕ}
    (hl : Odd l) (hq : Fintype.card K + 1 = 2 ^ a * l) (hα : 2 ≤ α) (hk : Odd k)
    (hα_le : α ≤ a + 1) (hn : Module.finrank K L = 2 ^ α * k) :
    2 ≤ a ∧ IsAllMaxRankSkewDecomp K L (FiniteField.frobeniusAlgEquivOfAlgebraic K L) α k :=
  ⟨two_le_of_card_add_one_eq_pow_two_mul hnsq hl hq,
    isAllMaxRankSkewDecomp_of_nondegenerate (two_ne_zero_of_not_isSquare_neg_one hnsq) hα hk hn
      (forall_mem_zpowers_frobenius K L) fun _ hi1 hi2 _ hb hb0 ↦
        nondegenerate_skewForm_finiteField_of_le hnsq hq hα hk hn hi1 hi2 (by omega) hb hb0⟩

/-- **Finite-field constant-rank decomposition for $\alpha > a + 1$ and $l = 1$**: when
$-1 \notin K^2$, $|K| + 1 = 2^a l$ ($l = 1$), $[L : K] = 2^\alpha k$ ($k$ odd, $\alpha > a + 1$),
$2 \le a$, $A^1$ decomposes via `cyclicSkewSummands`, $\mathcal{E}_i$ ($\dim n/2^i$) has rank $n$
for $i \le a$ and $n - 2$ for $i \ge a + 1$, with $\mathcal{V}_1, \mathcal{V}_2$ of rank $n - 2$. -/
theorem finiteField_skewSubspace_decomp_of_gt_of_odd_part_eq_one (hnsq : ¬ IsSquare (-1 : K))
    {a l α k : ℕ} (hl : l = 1) (hq : Fintype.card K + 1 = 2 ^ a * l)
    (hk : Odd k) (hα_gt : a + 1 < α) (hn : Module.finrank K L = 2 ^ α * k) :
    let σf := FiniteField.frobeniusAlgEquivOfAlgebraic K L
    let V₁ := skewFormImage K L σf (eigenspacePos K L σf k)
    let V₂ := skewFormImage K L σf (eigenspaceNeg K L σf k)
    2 ≤ a ∧ DirectSum.IsInternal (cyclicSkewSummands K L σf α k) ∧
    (∀ i : Finset.Icc 1 (α - 1),
      let E := skewFormImage K L σf (eigenspaceNeg K L σf (Module.finrank K L / 2 ^ (i : ℕ)))
      Module.finrank K E = Module.finrank K L / 2 ^ (i : ℕ) ∧
        ((i : ℕ) ≤ a → IsConstRankSubspace (Module.finrank K L) E) ∧
        (a + 1 ≤ (i : ℕ) → IsConstRankSubspace (Module.finrank K L - 2) E)) ∧
    (Module.finrank K V₁ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₁) ∧
    (Module.finrank K V₂ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₂) := by
  intro σf V₁ V₂; have hα : 2 ≤ α := by omega
  have h2K := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hgen := forall_mem_zpowers_frobenius K L
  have hsq : σf ^ 2 ≠ 1 := sq_ne_one_of_finrank_eq_pow_mul hα hk hn hgen
  have hq1 : Fintype.card K + 1 = 2 ^ a := by simpa [hl] using hq
  refine ⟨two_le_of_card_add_one_eq_pow_two_mul hnsq (hl ▸ odd_one) hq,
    isInternal_skewSubspace_eigenspace_decomp h2K hα hk hn hgen, fun i ↦ ?_,
    ⟨finrank_map_skewFormMap_eigenspacePos hα hk hn hgen,
      isConstRankSubspace_map_skewFormMap_eigenspacePos hα hk hn hgen⟩,
    ⟨finrank_map_skewFormMap_eigenspaceNeg h2K hα hk hn hgen,
      isConstRankSubspace_map_skewFormMap_eigenspaceNeg hα hk hn hgen⟩⟩
  have hi := Finset.mem_Icc.mp i.2; dsimp
  refine ⟨by rw [skewFormImage, finrank_map_skewFormMap hsq]
             exact finrank_eigenspaceNeg_div_pow_two h2K hα hk hn hgen hi.1 hi.2,
    fun hle ↦ ?_, fun hge f ⟨b, hb_mem, hfb⟩ hf0 ↦ hfb ▸
      (bilinRank_skewForm_finiteField_of_gt_of_eq_one hq1 hα hk hn hge hi.2 hb_mem
        (by rintro rfl; exact hf0 (hfb ▸ map_zero (skewFormMap K L σf)))).2⟩
  rw [isConstRankSubspace_finrank_iff_nondegenerate]; rintro f ⟨b, hb_mem, rfl⟩ hf0
  exact nondegenerate_skewForm_finiteField_of_le hnsq hq hα hk hn hi.1 hi.2 hle hb_mem
    (by rintro rfl; exact hf0 (map_zero (skewFormMap K L σf)))

end FiniteFieldDecompositions

/-! ### 2. Failure of Constant Rank When $\alpha > a + 1$ and $l > 1$ -/

section FiniteFieldMixedRank

/-- The subgroup $C = \{b \in L^\times : b^{2(q^{n/2^i} - 1)} = 1\}$ of $L^\times$. -/
@[expose] noncomputable def finiteFieldRemarkSubgroup (K L : Type*) [Field K] [Fintype K]
    [Field L] [Algebra K L] (i : ℕ) : Subgroup Lˣ :=
  (powMonoidHom (2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1)) : Lˣ →* Lˣ).ker

/-- Definitional unfolding of `finiteFieldRemarkSubgroup`. -/
theorem finiteFieldRemarkSubgroup_def (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] (i : ℕ) : finiteFieldRemarkSubgroup K L i =
      (powMonoidHom (2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1)) : Lˣ →* Lˣ).ker := rfl

@[simp, grind =]
theorem mem_finiteFieldRemarkSubgroup_iff {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] (i : ℕ) (u : Lˣ) : u ∈ finiteFieldRemarkSubgroup K L i ↔
      u ^ (2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1)) = 1 := Iff.rfl

private lemma two_mul_pow_sub_one_dvd_card_units {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {α k i : ℕ} (hnsq : ¬ IsSquare (-1 : K)) (hα : 2 ≤ α)
    (hn : Module.finrank K L = 2 ^ α * k) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) :
    2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1) ∣
      Fintype.card K ^ Module.finrank K L - 1 := by
  set m := Module.finrank K L / 2 ^ i
  obtain ⟨s, hs⟩ : 2 * m ∣ Module.finrank K L := by
    have hp1 : 2 ^ α = 2 ^ i * 2 ^ (α - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hp2 : 2 ^ α = 2 ^ (i - 1) * (2 * 2 ^ (α - i)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hm_val : m = 2 ^ (α - i) * k := by
      dsimp [m]; rw [hn, hp1, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos two_pos i)]
    exact ⟨2 ^ (i - 1), by rw [hn, hp2, hm_val]; ring⟩
  have hchar : ringChar K ≠ 2 := fun hc ↦ two_ne_zero_of_not_isSquare_neg_one hnsq
    (by simpa [hc] using ringChar.Nat.cast_ringChar (R := K))
  obtain ⟨r, hr⟩ := (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)).pow (n := m)
  have hqm_ge : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow m _ Fintype.card_pos
  have hq2m_ge : 1 ≤ Fintype.card K ^ (2 * m) := Nat.one_le_pow (2 * m) _ Fintype.card_pos
  have hfac : Fintype.card K ^ (2 * m) - 1 =
      (Fintype.card K ^ m + 1) * (Fintype.card K ^ m - 1) := by zify [hqm_ge, hq2m_ge]; ring
  have hdvd1 : 2 * (Fintype.card K ^ m - 1) ∣ Fintype.card K ^ (2 * m) - 1 :=
    ⟨r + 1, by rw [hfac, show Fintype.card K ^ m + 1 = 2 * (r + 1) by omega]; ring⟩
  refine dvd_trans hdvd1 ?_; rw [hs, pow_mul (Fintype.card K) (2 * m) s]
  have hsub := Nat.sub_dvd_pow_sub_pow (Fintype.card K ^ (2 * m)) 1 s; rwa [one_pow] at hsub

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- **Existence of a cyclic generator of $C$ of exact order $2(q^{n/2^i} - 1)$**. -/
theorem exists_generator_finiteFieldRemarkSubgroup (hnsq : ¬ IsSquare (-1 : K))
    {α k i : ℕ} (hα : 2 ≤ α) (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k)
    (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) :
    ∃ u : Lˣ, u ∈ finiteFieldRemarkSubgroup K L i ∧
      (∀ c ∈ finiteFieldRemarkSubgroup K L i, c ∈ Subgroup.zpowers u) ∧
      orderOf u = 2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hord_g : orderOf g = Fintype.card K ^ Module.finrank K L - 1 := by
    rw [hg, Nat.card_eq_fintype_card, Fintype.card_units,
      Module.card_eq_pow_finrank (K := K) (V := L)]
  set d := 2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1) with hd_def
  have hd_dvd : d ∣ orderOf g := hord_g ▸ two_mul_pow_sub_one_dvd_card_units hnsq hα hn hi1 hi2
  have hqm_gt : 1 < Fintype.card K ^ (Module.finrank K L / 2 ^ i) :=
    Nat.one_lt_pow (div_pow_two_pos hk hn (by omega)).ne' Fintype.one_lt_card
  let u : Lˣ := g ^ (orderOf g / d)
  have hu_ord : orderOf u = d := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd_dvd
  have hu_mem : u ∈ finiteFieldRemarkSubgroup K L i := by
    rw [mem_finiteFieldRemarkSubgroup_iff, ← hd_def, ← hu_ord, pow_orderOf_eq_one]
  have hcard_le : Nat.card (finiteFieldRemarkSubgroup K L i) ≤ d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr
      { toFun := fun x : finiteFieldRemarkSubgroup K L i ↦ ⟨x.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have hx := x.2; rwa [mem_finiteFieldRemarkSubgroup_iff,
            ← hd_def] at hx⟩⟩
        invFun := fun x : ({a : Lˣ | a ^ d = 1} : Finset Lˣ) ↦ ⟨x.1, by
          rw [mem_finiteFieldRemarkSubgroup_iff, ← hd_def]; exact (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }, Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le (α := Lˣ) (by omega)
  have heq : Subgroup.zpowers u = finiteFieldRemarkSubgroup K L i :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu_mem)
      (by rw [Nat.card_zpowers, hu_ord]; exact hcard_le)
  exact ⟨u, hu_mem, fun c hc ↦ heq ▸ hc, hu_ord⟩

/-- **Odd-exponent characterization of $E_i \setminus \{0\}$**: for $u \in L^\times$ of order
$2(q^{n/2^i} - 1)$ and $s \in \mathbb{N}$, $(u^s : L) \in E_i$ if and only if `Odd s`. -/
theorem mem_eigenspaceNeg_pow_iff_odd (hnsq : ¬ IsSquare (-1 : K)) {α k i : ℕ}
    (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) (hi2 : i ≤ α - 1) {u : Lˣ}
    (hu_ord : orderOf u = 2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1)) (s : ℕ) :
    ((u ^ s : Lˣ) : L) ∈ eigenspaceNeg K L (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      (Module.finrank K L / 2 ^ i) ↔ Odd s := by
  set m := Module.finrank K L / 2 ^ i; set M := Fintype.card K ^ m - 1
  have hqm_gt : 1 < Fintype.card K ^ m :=
    Nat.one_lt_pow (div_pow_two_pos hk hn (by omega)).ne' Fintype.one_lt_card
  have huM_ne1 : u ^ M ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd (by omega : 0 < M) (orderOf_dvd_of_pow_eq_one h1); omega
  have hu2M : (u ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm M 2, ← hu_ord, pow_orderOf_eq_one]
  have huM_val : ((u ^ M : Lˣ) : L) = -1 :=
    (sq_eq_one_iff.mp (by rw [← Units.val_pow_eq_pow_val, hu2M, Units.val_one])).resolve_left
      fun h1 ↦ huM_ne1 (Units.ext h1)
  rw [mem_eigenspaceNeg_iff, frobenius_pow_apply,
    show (((u ^ s : Lˣ) : L)) ^ (Fintype.card K ^ m) =
        (((u ^ M : Lˣ) ^ s : Lˣ) : L) * ((u ^ s : Lˣ) : L) by
      rw [show Fintype.card K ^ m = M + 1 by omega, pow_succ]; congr 1
      simp only [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm s M],
    Units.val_pow_eq_pow_val, huM_val]
  rcases Nat.even_or_odd s with hev | hodd
  · simp only [Even.neg_one_pow hev, one_mul, Nat.not_odd_iff_even.mpr hev, iff_false]; intro heq
    have h2z : (2 : L) * ((u ^ s : Lˣ) : L) = 0 := by
      calc (2 : L) * ((u ^ s : Lˣ) : L) = ((u ^ s : Lˣ) : L) - (-((u ^ s : Lˣ) : L)) := by ring
        _ = 0 := by rw [← heq, sub_self]
    exact (mul_eq_zero.mp h2z).elim (two_ne_zero_algebra hnsq) (u ^ s).ne_zero
  · simp [Odd.neg_one_pow hodd, hodd]

private lemma skewNormWitness_frobenius_eq_pow (d : ℕ) (b : L) :
    skewNormWitness (FiniteField.frobeniusAlgEquivOfAlgebraic K L) d b =
      b ^ ((Fintype.card K ^ (2 * d) - 1) / (Fintype.card K ^ 2 - 1)) := by
  have hq2_gt : 1 < Fintype.card K ^ 2 := Nat.one_lt_pow (by decide : 2 ≠ 0) Fintype.one_lt_card
  rw [skewNormWitness_def, show (∏ j ∈ Finset.range d,
        (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ (2 * j)) b) =
      ∏ j ∈ Finset.range d, b ^ ((Fintype.card K ^ 2) ^ j) from
    Finset.prod_congr rfl fun j _ ↦ by rw [frobenius_pow_apply, pow_mul],
    Finset.prod_pow_eq_pow_sum, Nat.geomSum_eq hq2_gt, ← pow_mul]

/-- **Degeneracy characterization on $E_i$ via odd multiples of $l$**: for $\alpha > a + 1$,
$|K| + 1 = 2^a l$ ($l$ odd), $a + 1 \le i \le \alpha - 1$, $u$ of order $2(q^{n/2^i} - 1)$, `Odd s`,
and $t = (q^{n/2^i} - 1)/(q + 1)$, $\eta_i = (u : L)^{s t}$ and $f_{(u^s : L), \sigma_f}$ is
degenerate iff $\mathrm{ord}(\eta_i) = 2^{a + 1}$, iff $\gcd(2^{a + 1} l, s) = l$, iff
$l \mid s \wedge \mathrm{Odd}\;(s / l)$. -/
theorem not_nondegenerate_skewForm_pow_iff_remark (hnsq : ¬ IsSquare (-1 : K))
    {a l α k i : ℕ} (hl : Odd l) (hq : Fintype.card K + 1 = 2 ^ a * l)
    (hk : Odd k) (hα_gt : a + 1 < α) (hn : Module.finrank K L = 2 ^ α * k)
    (hia : a + 1 ≤ i) (hi2 : i ≤ α - 1) {u : Lˣ}
    (hu_ord : orderOf u = 2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1))
    {s : ℕ} (hs : Odd s) :
    let σf := FiniteField.frobeniusAlgEquivOfAlgebraic K L; let b := ((u ^ s : Lˣ) : L)
    let w := skewNormWitness σf (Module.finrank K L / 2 ^ (i + 1)) b; let η := σf w / w
    let t := (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1) / (Fintype.card K + 1)
    η = (u : L) ^ (s * t) ∧
    (¬ (skewForm K L σf b : LinearMap.BilinForm K L).Nondegenerate ↔ orderOf η = 2 ^ (a + 1)) ∧
    (orderOf η = 2 ^ (a + 1) ↔ Nat.gcd (2 ^ (a + 1) * l) s = l) ∧
    (Nat.gcd (2 ^ (a + 1) * l) s = l ↔ l ∣ s ∧ Odd (s / l)) := by
  intro σf b w η t; have hα : 2 ≤ α := by omega
  have hb_mem := (mem_eigenspaceNeg_pow_iff_odd hnsq hk hn hi2 hu_ord s).mpr hs
  have hb0 : b ≠ 0 := (u ^ s).ne_zero
  obtain ⟨_, _, _, hη_w, hη_q1, hη_2q1⟩ :=
    finiteField_skewNormWitness_and_ratio_pow hα hk hn hi2 hb_mem hb0
  let d := Module.finrank K L / 2 ^ (i + 1)
  have h2d_eq : Module.finrank K L / 2 ^ i = 2 * d := div_pow_two_eq_two_mul_succ hα hn hi2
  have hq_ge : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq2_sub : Fintype.card K ^ 2 - 1 = (Fintype.card K - 1) * (Fintype.card K + 1) := by
    have hq2_ge : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ hq_ge; zify [hq_ge, hq2_ge]; ring
  have hq2_dvd : Fintype.card K ^ 2 - 1 ∣ Fintype.card K ^ (2 * d) - 1 := by
    rw [pow_mul]; have hsub := Nat.sub_dvd_pow_sub_pow (Fintype.card K ^ 2) 1 d
    rwa [one_pow] at hsub
  have hq1_dvd2d := add_one_dvd_pow_two_mul_sub_one (m := d) hq_ge
  have hq1_dvd : Fintype.card K + 1 ∣ Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1 :=
    h2d_eq.symm ▸ hq1_dvd2d
  have ht_eq : ((Fintype.card K ^ (2 * d) - 1) / (Fintype.card K ^ 2 - 1)) *
      (Fintype.card K - 1) = t := by
    dsimp [t]; rw [h2d_eq]
    apply Nat.mul_right_cancel (Nat.pos_of_ne_zero (by omega : Fintype.card K + 1 ≠ 0))
    rw [Nat.div_mul_cancel hq1_dvd2d, mul_assoc, ← hq2_sub, Nat.div_mul_cancel hq2_dvd]
  have hη_ust : η = (u : L) ^ (s * t) := by
    change σf w / w = _; rw [hη_w]; change (skewNormWitness σf d b) ^ (Fintype.card K - 1) = _
    rw [skewNormWitness_frobenius_eq_pow, ← pow_mul, ht_eq]
    simp only [b, Units.val_pow_eq_pow_val, ← pow_mul]
  have h2q1_eq : 2 * (Fintype.card K + 1) = 2 ^ (a + 1) * l := by rw [hq, pow_succ']; ring
  have hη_q1_ne1 : η ^ (2 ^ a * l) ≠ 1 := by
    rw [← hq, hη_q1]; exact (one_ne_neg_one_algebra (L := L) hnsq).symm
  have hη_2q1_eq1 : η ^ (2 ^ (a + 1) * l) = 1 := by rw [← h2q1_eq]; exact hη_2q1
  have hdeg_iff_pow :
      ¬ (skewForm K L σf b : LinearMap.BilinForm K L).Nondegenerate ↔ η ^ (2 ^ i) = 1 :=
    not_nondegenerate_skewForm_iff_pow_eq_one_of_mem_eigenspaceNeg hα hn
      (forall_mem_zpowers_frobenius K L) (by omega) hi2 hb_mem hb0
  have hdeg_iff_ord : ¬ (skewForm K L σf b : LinearMap.BilinForm K L).Nondegenerate ↔
      orderOf η = 2 ^ (a + 1) := by
    rw [hdeg_iff_pow]
    refine ⟨fun hpow ↦ ?_, fun hord ↦ orderOf_dvd_iff_pow_eq_one.mp (hord ▸ Nat.pow_dvd_pow 2 hia)⟩
    have hdvd_2al := orderOf_dvd_of_pow_eq_one hη_2q1_eq1
    obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)
    rw [hr_eq] at hdvd_2al ⊢; by_cases hra : r ≤ a
    · exact False.elim (hη_q1_ne1 (orderOf_dvd_iff_pow_eq_one.mp
        (hr_eq ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hra) l)))
    · have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
        ((hl.coprime_two_left.pow_left r).dvd_of_dvd_mul_right hdvd_2al)
      rw [show r = a + 1 by omega]
  have ht_pos : 0 < t := by
    have hd_pos : 0 < d := div_pow_two_pos hk hn (by omega)
    have := Nat.one_lt_pow (by omega : 2 * d ≠ 0) (Fintype.one_lt_card (α := K))
    exact Nat.div_pos (Nat.le_of_dvd (by rw [h2d_eq]; omega) hq1_dvd) (by omega)
  have hu_ord_eq : orderOf u = (2 ^ (a + 1) * l) * t := by
    rw [hu_ord, show Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1 = t * (Fintype.card K + 1)
      from (Nat.div_mul_cancel hq1_dvd).symm, ← mul_assoc, mul_comm 2 t, mul_assoc, h2q1_eq]; ring
  have hord_η_formula : orderOf η = (2 ^ (a + 1) * l) / Nat.gcd (2 ^ (a + 1) * l) s := by
    rw [← show (((u ^ (s * t) : Lˣ) : L)) = η by simp [hη_ust], orderOf_units, orderOf_pow u,
      hu_ord_eq, Nat.gcd_mul_right]; exact Nat.mul_div_mul_right _ _ ht_pos
  have hord_iff_gcd : orderOf η = 2 ^ (a + 1) ↔ Nat.gcd (2 ^ (a + 1) * l) s = l := by
    rw [hord_η_formula]; set g := Nat.gcd (2 ^ (a + 1) * l) s
    refine ⟨fun hdiv ↦ Nat.mul_left_cancel (pow_pos two_pos (a + 1)) ?_,
      fun hgl ↦ by rw [hgl, Nat.mul_div_cancel _ hl.pos]⟩
    calc 2 ^ (a + 1) * g = (2 ^ (a + 1) * l) / g * g := by rw [hdiv]
      _ = 2 ^ (a + 1) * l := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hgcd_iff_odd_mul : Nat.gcd (2 ^ (a + 1) * l) s = l ↔ l ∣ s ∧ Odd (s / l) := by
    rw [(hs.coprime_two_left.pow_left (a + 1)).gcd_mul_left_cancel l]
    refine ⟨fun hgl ↦ ?_, fun ⟨hdvd, _⟩ ↦ Nat.gcd_eq_left hdvd⟩
    have hdvd : l ∣ s := hgl ▸ Nat.gcd_dvd_right l s
    refine ⟨hdvd, ?_⟩; obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m hl.pos]; exact (Nat.odd_mul.mp hs).2
  exact ⟨hη_ust, hdeg_iff_ord, hord_iff_gcd, hgcd_iff_odd_mul⟩

/-- **Existence of degenerate and nondegenerate forms in $\mathcal{E}_i$**: when $\alpha > a + 1$
and $l > 1$ ($l$ odd, $|K| + 1 = 2^a l$, $a + 1 \le i \le \alpha - 1$), $f_{(u^l : L), \sigma_f}$
has rank $n - 2$ and $f_{(u : L), \sigma_f}$ has rank $n$, so $\mathcal{E}_i$ is neither an $n$- nor
an $(n - 2)$-subspace. -/
theorem exists_degenerate_and_nondegenerate_on_eigenspaceNeg (hnsq : ¬ IsSquare (-1 : K))
    {a l α k i : ℕ} (hl : Odd l) (hl_gt : 1 < l) (hq : Fintype.card K + 1 = 2 ^ a * l)
    (hk : Odd k) (hα_gt : a + 1 < α) (hn : Module.finrank K L = 2 ^ α * k)
    (hia : a + 1 ≤ i) (hi2 : i ≤ α - 1) :
    let σf := FiniteField.frobeniusAlgEquivOfAlgebraic K L
    let ℰi := skewFormImage K L σf (eigenspaceNeg K L σf (Module.finrank K L / 2 ^ i))
    ∃ u : Lˣ, u ∈ finiteFieldRemarkSubgroup K L i ∧
      orderOf u = 2 * (Fintype.card K ^ (Module.finrank K L / 2 ^ i) - 1) ∧
      let ful := skewForm K L σf ((u ^ l : Lˣ) : L); let fu := skewForm K L σf (u : L)
      ful ∈ ℰi ∧ ful ≠ 0 ∧ ¬ (ful : LinearMap.BilinForm K L).Nondegenerate ∧
      bilinRank (ful : LinearMap.BilinForm K L) = Module.finrank K L - 2 ∧
      fu ∈ ℰi ∧ fu ≠ 0 ∧ (fu : LinearMap.BilinForm K L).Nondegenerate ∧
      bilinRank (fu : LinearMap.BilinForm K L) = Module.finrank K L ∧
      ¬ IsConstRankSubspace (Module.finrank K L) ℰi ∧
      ¬ IsConstRankSubspace (Module.finrank K L - 2) ℰi := by
  intro σf ℰi; have hα : 2 ≤ α := by omega
  have hgen := forall_mem_zpowers_frobenius K L
  have hsq : σf ^ 2 ≠ 1 := sq_ne_one_of_finrank_eq_pow_mul hα hk hn hgen
  obtain ⟨u, hu_mem, _, hu_ord⟩ :=
    exists_generator_finiteFieldRemarkSubgroup hnsq hα hk hn (by omega) hi2
  have hful_mem : skewForm K L σf ((u ^ l : Lˣ) : L) ∈ ℰi :=
    ⟨_, (mem_eigenspaceNeg_pow_iff_odd hnsq hk hn hi2 hu_ord l).mpr hl, rfl⟩
  have hfu_mem : skewForm K L σf (u : L) ∈ ℰi :=
    ⟨_, by simpa using (mem_eigenspaceNeg_pow_iff_odd hnsq hk hn hi2 hu_ord 1).mpr odd_one, rfl⟩
  have hful_ne : skewForm K L σf ((u ^ l : Lˣ) : L) ≠ 0 :=
    fun h ↦ (u ^ l).ne_zero ((skewForm_eq_zero_iff_of_sq_ne_one hsq _).mp h)
  have hfu_ne : skewForm K L σf (u : L) ≠ 0 :=
    fun h ↦ u.ne_zero ((skewForm_eq_zero_iff_of_sq_ne_one hsq _).mp h)
  obtain ⟨_, hdeg_l, hord_l, hgcd_l⟩ :=
    not_nondegenerate_skewForm_pow_iff_remark hnsq hl hq hk hα_gt hn hia hi2 hu_ord hl
  have hdeg_ul : ¬ (skewForm K L σf ((u ^ l : Lˣ) : L) : LinearMap.BilinForm K L).Nondegenerate :=
    hdeg_l.mpr (hord_l.mpr (hgcd_l.mpr ⟨dvd_rfl, by rw [Nat.div_self hl.pos]; exact odd_one⟩))
  obtain ⟨_, hdeg_1, hord_1, hgcd_1⟩ :=
    not_nondegenerate_skewForm_pow_iff_remark hnsq hl hq hk hα_gt hn hia hi2 hu_ord odd_one
  have hnd_u : (skewForm K L σf (u : L) : LinearMap.BilinForm K L).Nondegenerate := by
    simpa using not_not.mp (show ¬ ¬ (skewForm K L σf ((u ^ 1 : Lˣ) : L) :
        LinearMap.BilinForm K L).Nondegenerate by
      rw [hdeg_1, hord_1, hgcd_1]; rintro ⟨hdvd, _⟩; have := Nat.le_of_dvd one_pos hdvd; omega)
  have hrk_ul := bilinRank_skewForm_eq_sub_two_of_deg hα hn hgen (u ^ l).ne_zero hdeg_ul
  have hrk_u := (bilinRank_eq_finrank_iff_nondegenerate
    (skewForm K L σf (u : L) : LinearMap.BilinForm K L)).mpr hnd_u
  have hn_pos : 0 < Module.finrank K L := Module.finrank_pos
  have hn_ne : Module.finrank K L - 2 ≠ Module.finrank K L := by omega
  exact ⟨u, hu_mem, hu_ord, hful_mem, hful_ne, hdeg_ul, hrk_ul, hfu_mem, hfu_ne, hnd_u, hrk_u,
    fun hc ↦ hn_ne (hrk_ul.symm.trans (hc _ hful_mem hful_ne)),
    fun hc ↦ hn_ne ((hc _ hfu_mem hfu_ne).symm.trans hrk_u)⟩

end FiniteFieldMixedRank

/-! ### 3. Unramified Cyclic Extensions of $\mathbb{Q}_p$ -/

noncomputable section PadicUnramified
open IntermediateField ValuativeRel

/-- If $-1 \notin \mathbb{Q}_p^2$ and $p + 1 = 2^a l$ ($l$ odd, $1 \le a$), $p \equiv 3 \pmod{4}$
and $2 \le a$. -/
theorem two_le_of_prime_add_one_eq_pow_two_mul {p a l : ℕ} [Fact p.Prime]
    (hnsq : ¬ IsSquare (-1 : ℚ_[p])) (ha : 1 ≤ a) (hl : Odd l) (hp1 : p + 1 = 2 ^ a * l) :
    p % 4 = 3 ∧ 2 ≤ a := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl; obtain ⟨m, rfl⟩ := hl; rcases a with _ | a
    · omega
    · have := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a + 1 ≠ 0)) (2 * m + 1); omega
  have hmod3 : p % 4 = 3 := by
    by_contra hne3; apply hnsq; let _ : Fintype 𝓀[ℚ_[p]] := Fintype.ofFinite _
    have hcard : Fintype.card 𝓀[ℚ_[p]] = p := by
      simpa only [Nat.card_eq_fintype_card] using Padic.natCard_residueField p
    have hres_sq : IsSquare (-1 : 𝓀[ℚ_[p]]) :=
      FiniteField.isSquare_neg_one_iff.mpr (by rw [hcard]; exact hne3)
    have hlift : IsSquare (Units.map (Subring.subtype 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] →* ℚ_[p])
        (-1 : 𝒪[ℚ_[p]]ˣ)) :=
      (TauCeti.isSquare_unitsMap_subtype_iff (Padic.isUnit_two_integerRing hp_ne2)
        (-1 : 𝒪[ℚ_[p]]ˣ)).mpr (by simpa using Units.isSquare_coe_iff.mp hres_sq)
    exact Units.isSquare_coe_iff.mpr (by simpa using hlift)
  have h4 : 4 ∣ p + 1 := by omega
  rw [hp1] at h4; obtain ⟨m, rfl⟩ := hl; refine ⟨hmod3, ?_⟩; rcases a with _ | _ | a <;> omega

/-- Canonical degree-$n$ unramified extension of $\mathbb{Q}_p$ in `AlgebraicClosure ℚ_[p]`. -/
abbrev padicUnramifiedExt (p n : ℕ) [Fact p.Prime] :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n

private local instance instPadicUnramValRel (p n : ℕ) [Fact p.Prime] :
    ValuativeRel (padicUnramifiedExt p n) :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) _
private local instance instPadicUnramTop (p n : ℕ) [Fact p.Prime] :
    TopologicalSpace (padicUnramifiedExt p n) :=
  TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) _
private local instance instPadicUnramLocal (p n : ℕ) [Fact p.Prime] :
    IsNonarchimedeanLocalField (padicUnramifiedExt p n) :=
  TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) _
private local instance instPadicUnramValExt (p n : ℕ) [Fact p.Prime] :
    ValuativeExtension ℚ_[p] (padicUnramifiedExt p n) :=
  TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) _
private local instance instPadicUnramIsUnram (p n : ℕ) [Fact p.Prime] :
    TauCeti.IsUnramified ℚ_[p] (padicUnramifiedExt p n) := TauCeti.isUnramified_unramifiedExtension

/-- Arithmetic Frobenius of $\mathrm{padicUnramifiedExt}\;p\;n / \mathbb{Q}_p$. -/
def padicUnramifiedFrobenius (p n : ℕ) [Fact p.Prime] :
    padicUnramifiedExt p n ≃ₐ[ℚ_[p]] padicUnramifiedExt p n :=
  TauCeti.frobeniusAlgEquiv (K := ℚ_[p]) (L := padicUnramifiedExt p n)

/-- `padicUnramifiedFrobenius p n` generates $\mathrm{Gal}(L / \mathbb{Q}_p)$. -/
theorem forall_mem_zpowers_padicUnramifiedFrobenius (p n : ℕ) [Fact p.Prime]
    (τ : padicUnramifiedExt p n ≃ₐ[ℚ_[p]] padicUnramifiedExt p n) :
    τ ∈ Subgroup.zpowers (padicUnramifiedFrobenius p n) := by
  rw [show Subgroup.zpowers (padicUnramifiedFrobenius p n) = ⊤ from
    TauCeti.zpowers_frobeniusAlgEquiv (K := ℚ_[p]) (L := padicUnramifiedExt p n)]
  exact Subgroup.mem_top τ

/-- On $(p^n - 1)$-th roots of unity ($n \neq 0$), Frobenius acts by $x \mapsto x^p$. -/
theorem padicUnramifiedFrobenius_apply_of_pow_eq_one {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    {x : padicUnramifiedExt p n} (hx : x ^ (p ^ n - 1) = 1) :
    padicUnramifiedFrobenius p n x = x ^ p := by
  have hx_self : x ^ (Nat.card 𝓀[ℚ_[p]] ^ n) = x := by
    rw [Padic.natCard_residueField p,
      ← Nat.sub_add_cancel (Nat.one_le_pow n p (Fact.out : p.Prime).pos), pow_succ, hx, one_mul]
  have hfrob := TauCeti.frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self
    (K := ℚ_[p]) (L := padicUnramifiedExt p n) hn hx_self
  rwa [Padic.natCard_residueField p] at hfrob

/-- For $n \neq 0$, `padicUnramifiedExt p n` has degree $n$ and is generated by a primitive
$(p^n - 1)$-th root of unity $\theta$ with $\sigma(\theta) = \theta^p$. -/
theorem exists_primitiveRoot_padicUnramifiedExt {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    Module.finrank ℚ_[p] (padicUnramifiedExt p n) = n ∧
    ∃ θ : padicUnramifiedExt p n, IsPrimitiveRoot θ (p ^ n - 1) ∧
      IntermediateField.adjoin ℚ_[p] {θ} = ⊤ ∧ padicUnramifiedFrobenius p n θ = θ ^ p := by
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one
    (K := ℚ_[p]) (AlgebraicClosure ℚ_[p]) hn
  have hL_eq : padicUnramifiedExt p n = ℚ_[p]⟮ζ⟯ :=
    TauCeti.unramifiedExtension_eq_adjoin_simple hn hζ
  rw [Padic.natCard_residueField p] at hζ
  let θ : padicUnramifiedExt p n := ⟨ζ, hL_eq ▸ IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
  have hθ_prim : IsPrimitiveRoot θ (p ^ n - 1) :=
    hζ.of_map_of_injective (f := (padicUnramifiedExt p n).val)
      (padicUnramifiedExt p n).val.injective
  refine ⟨TauCeti.finrank_unramifiedExtension hn, θ, hθ_prim, IntermediateField.map_injective _
    ((IntermediateField.lift_adjoin_simple ℚ_[p] (padicUnramifiedExt p n) θ).trans
      (hL_eq.symm.trans (IntermediateField.lift_top ℚ_[p] _).symm)),
    padicUnramifiedFrobenius_apply_of_pow_eq_one hn hθ_prim.pow_eq_one⟩

/-- In $L = \mathrm{padicUnramifiedExt}\;p\;n$ with $-1 \notin \mathbb{Q}_p^2$, $p + 1 = 2^a l$,
and $n = 2^\alpha k$ ($k$ odd, $2 \le \alpha \le a + 1$), every $b \in E_i \setminus \{0\}$
($1 \le i \le \alpha - 1$) gives nondegenerate $f_{b, \sigma}$. -/
theorem nondegenerate_skewForm_padicUnramifiedExt {p a l n α k i : ℕ} [Fact p.Prime]
    (hnsq : ¬ IsSquare (-1 : ℚ_[p])) (hp1 : p + 1 = 2 ^ a * l) (hα : 2 ≤ α) (hk : Odd k)
    (hα_le : α ≤ a + 1) (hn : n = 2 ^ α * k) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1)
    {b : padicUnramifiedExt p n}
    (hb_mem : b ∈ eigenspaceNeg ℚ_[p] (padicUnramifiedExt p n) (padicUnramifiedFrobenius p n)
      (Module.finrank ℚ_[p] (padicUnramifiedExt p n) / 2 ^ i)) (hb0 : b ≠ 0) :
    (skewForm ℚ_[p] (padicUnramifiedExt p n) (padicUnramifiedFrobenius p n) b :
      LinearMap.BilinForm ℚ_[p] (padicUnramifiedExt p n)).Nondegenerate := by
  have hn_pos : 0 < n := hn ▸ Nat.mul_pos (pow_pos two_pos α) hk.pos
  have hfin_eq : Module.finrank ℚ_[p] (padicUnramifiedExt p n) = 2 ^ α * k :=
    (TauCeti.finrank_unramifiedExtension hn_pos.ne').trans hn
  let σ := padicUnramifiedFrobenius p n; by_contra hdeg
  obtain ⟨hpow, hση⟩ := (not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg hα hk hfin_eq
    (forall_mem_zpowers_padicUnramifiedFrobenius p n) hi1 hi2 hb_mem hb0).mp hdeg
  let w := skewNormWitness σ (Module.finrank ℚ_[p] (padicUnramifiedExt p n) / 2 ^ (i + 1)) b
  let η := σ w / w; change η ^ (2 ^ i) = 1 at hpow; change σ η = -η⁻¹ at hση
  have hdvd_p1 : 2 ^ i ∣ p + 1 := hp1 ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : i ≤ a)) l
  obtain ⟨m, rfl⟩ : 2 ∣ n := by
    rw [hn, show 2 ^ α = 2 * 2 ^ (α - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      mul_assoc]; exact dvd_mul_right 2 _
  have hη_pn : η ^ (p ^ (2 * m) - 1) = 1 := by
    obtain ⟨r, hr⟩ := dvd_trans hdvd_p1 (add_one_dvd_pow_two_mul_sub_one (Fact.out : p.Prime).pos)
    rw [hr, pow_mul, hpow, one_pow]
  have hση_pow : σ η = η ^ p := padicUnramifiedFrobenius_apply_of_pow_eq_one hn_pos.ne' hη_pn
  have hη_ne0 : η ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, zero_pow (pow_ne_zero i two_ne_zero)] at hpow; exact hpow)
  have hprod_pos1 : σ η * η = 1 := by
    rw [hση_pow, ← pow_succ]; obtain ⟨r, hr⟩ := hdvd_p1; rw [hr, pow_mul, hpow, one_pow]
  exact one_ne_neg_one_algebra hnsq
    (hprod_pos1.symm.trans (by rw [hση, neg_mul, inv_mul_cancel₀ hη_ne0]))

/-- **Constant-rank decomposition for `padicUnramifiedExt p n` over $\mathbb{Q}_p$**: under
$-1 \notin \mathbb{Q}_p^2$, $p + 1 = 2^a l$ ($l$ odd, $a \ge 1$), and $n = 2^\alpha k$ ($k$ odd,
$2 \le \alpha \le a + 1$), $2 \le a$, $[L : \mathbb{Q}_p] = n$, $\mathrm{Gal}(L/\mathbb{Q}_p) =
\langle \sigma \rangle$, and `IsAllMaxRankSkewDecomp ℚ_[p] L σ α k`. -/
theorem padicUnramifiedExt_skewSubspace_decomp {p a l n α k : ℕ} [Fact p.Prime]
    (hnsq : ¬ IsSquare (-1 : ℚ_[p])) (ha : 1 ≤ a) (hl : Odd l) (hp1 : p + 1 = 2 ^ a * l)
    (hα : 2 ≤ α) (hk : Odd k) (hα_le : α ≤ a + 1) (hn : n = 2 ^ α * k) :
    let L := padicUnramifiedExt p n; let σ := padicUnramifiedFrobenius p n
    2 ≤ a ∧ Module.finrank ℚ_[p] L = n ∧ (∀ τ : L ≃ₐ[ℚ_[p]] L, τ ∈ Subgroup.zpowers σ) ∧
      IsAllMaxRankSkewDecomp ℚ_[p] L σ α k := by
  intro L σ; have hn_pos : 0 < n := hn ▸ Nat.mul_pos (pow_pos two_pos α) hk.pos
  have hfin : Module.finrank ℚ_[p] L = n := TauCeti.finrank_unramifiedExtension hn_pos.ne'
  have hgen := forall_mem_zpowers_padicUnramifiedFrobenius p n
  exact ⟨(two_le_of_prime_add_one_eq_pow_two_mul hnsq ha hl hp1).2, hfin, hgen,
    isAllMaxRankSkewDecomp_of_nondegenerate (two_ne_zero_of_not_isSquare_neg_one hnsq) hα hk
      (hfin.trans hn) hgen fun _ hi1 hi2 _ hb hb0 ↦
        nondegenerate_skewForm_padicUnramifiedExt hnsq hp1 hα hk hα_le hn hi1 hi2 hb hb0⟩

/-- **Existence of a cyclic degree-$n$ extension of $\mathbb{Q}_p$ with rank decomposition**. -/
theorem exists_cyclic_padic_skewSubspace_decomp {p a l n α k : ℕ} [Fact p.Prime]
    (hnsq : ¬ IsSquare (-1 : ℚ_[p])) (ha : 1 ≤ a) (hl : Odd l) (hp1 : p + 1 = 2 ^ a * l)
    (hα : 2 ≤ α) (hk : Odd k) (hα_le : α ≤ a + 1) (hn : n = 2 ^ α * k) :
    2 ≤ a ∧ ∃ (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
      (_ : FiniteDimensional ℚ_[p] L) (_ : IsGalois ℚ_[p] L) (σ : L ≃ₐ[ℚ_[p]] L),
      Module.finrank ℚ_[p] L = n ∧ (∀ τ : L ≃ₐ[ℚ_[p]] L, τ ∈ Subgroup.zpowers σ) ∧
      IsAllMaxRankSkewDecomp ℚ_[p] L σ α k := by
  obtain ⟨ha2, hfin, hgen, hrest⟩ :=
    padicUnramifiedExt_skewSubspace_decomp hnsq ha hl hp1 hα hk hα_le hn
  exact ⟨ha2, padicUnramifiedExt p n, inferInstance, inferInstance, padicUnramifiedFrobenius p n,
    hfin, hgen, hrest⟩

end PadicUnramified

/-! ### 4. Irreducibility of $X^4 + 1$ and $\mathrm{Alt}_{\mathbb{Q}_2}(L)$ Decompositions -/

section PadicTwoQuartic

open Polynomial

/-- Using `TauCeti.padicTwoSquareClassBasis`, none of $-1, 2, -2$ is a square in $\mathbb{Q}_2$. -/
theorem not_isSquare_neg_one_two_neg_two_padicTwo :
    ¬ IsSquare (-1 : ℚ_[2]) ∧ ¬ IsSquare (2 : ℚ_[2]) ∧ ¬ IsSquare (-2 : ℚ_[2]) := by
  let u2 := Units.mk0 (2 : ℚ_[2]) two_ne_zero
  have hb0 : TauCeti.padicTwoSquareClassBasis 0 = TauCeti.squareClass (-1 : ℚ_[2]ˣ) := by
    simp [TauCeti.coe_padicTwoSquareClassBasis]
  have hb1 : TauCeti.padicTwoSquareClassBasis 1 = TauCeti.squareClass u2 := by
    simp [u2, TauCeti.coe_padicTwoSquareClassBasis]
  have hne01 : TauCeti.padicTwoSquareClassBasis 0 + TauCeti.padicTwoSquareClassBasis 1 ≠ 0 :=
    fun hsum ↦ absurd (TauCeti.padicTwoSquareClassBasis.injective
      ((eq_neg_of_add_eq_zero_left hsum).trans (by
        rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]))) (by decide)
  have hsq (u : ℚ_[2]ˣ) (hu : IsSquare (u : ℚ_[2])) : TauCeti.squareClass u = 0 :=
    (TauCeti.squareClass_eq_zero_iff u).mpr (Units.isSquare_coe_iff.mp hu)
  refine ⟨fun h ↦ TauCeti.padicTwoSquareClassBasis.ne_zero 0 (hb0.trans (hsq _ (by simpa using h))),
    fun h ↦ TauCeti.padicTwoSquareClassBasis.ne_zero 1 (hb1.trans (hsq _ (by simpa [u2] using h))),
    fun h ↦ hne01 ?_⟩
  rw [hb0, hb1, ← TauCeti.squareClass_mul]; exact hsq _ (by simpa [u2] using h)

/-- **Irreducibility of $X^4 + 1$ over $\mathbb{Q}_2$**. -/
theorem irreducible_X_pow_four_add_one_padicTwo : Irreducible (X ^ 4 + 1 : ℚ_[2][X]) :=
  irreducible_X_pow_four_add_one_iff.mpr not_isSquare_neg_one_two_neg_two_padicTwo

/-- Over $\mathbb{Q}_2$, $-1$ is not a sum of two squares (`(-1, -1)_2 = -1`). -/
theorem not_exists_sq_add_sq_eq_neg_one_padicTwo :
    ¬ ∃ x y : ℚ_[2], x ^ 2 + y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  have hhs1 : TauCeti.hilbertSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) = 1 :=
    (TauCeti.hilbertSymbol_eq_one_iff (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)).mpr
      ⟨x, y, by simp only [Units.val_neg, Units.val_one]; linear_combination -hxy⟩
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact hne (hhs1.symm.trans TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo)

private lemma exists_mem_eigenspaceNeg_two_of_four_dvd_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (h2 : (2 : K) ≠ 0) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (h4 : 4 ∣ Module.finrank K L) :
    ∃ u : L, u ≠ 0 ∧ (σ ^ 2) u = -u ∧ (σ ^ 4) u = u := by
  have hn_pos : 0 < Module.finrank K L := Module.finrank_pos
  have h2dvd : 2 ∣ Module.finrank K L := dvd_trans ⟨2, rfl⟩ h4
  have hsup := eigenspacePos_two_mul_eq_sup h2 σ 2
  have hdisj := disjoint_eigenspacePos_eigenspaceNeg h2 σ 2
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (eigenspacePos K L σ 2) (eigenspaceNeg K L σ 2)
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at hdim
  have hdim2 : Module.finrank K (eigenspacePos K L σ 2) = 2 :=
    finrank_fixedSubfield_of_dvd hσ two_pos h2dvd
  have hdim4 : Module.finrank K (eigenspacePos K L σ 4) = 4 :=
    finrank_fixedSubfield_of_dvd hσ (by decide) h4
  change Module.finrank K (eigenspacePos K L σ 4) = _ at hdim
  rw [hdim4, hdim2] at hdim
  have hne_bot : eigenspaceNeg K L σ 2 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hu2 : (σ ^ 2) u = -u := (mem_eigenspaceNeg_iff σ 2 u).mp hu_mem
  have hu4 : (σ ^ 4) u = u :=
    (mem_eigenspacePos_iff σ 4 u).mp (eigenspaceNeg_le_pos_two_mul σ 2 hu_mem)
  exact ⟨u, hu0, hu2, hu4⟩

/-- In any cyclic Galois extension $L / K$ of degree divisible by $4$ over a field $K$ where $-1$
is not a sum of two squares, $-1$ is not a square in $L$ (Witt's obstruction to embedding
$K(\sqrt{-1}) / K$ into a cyclic degree-$4$ extension). -/
theorem not_isSquare_neg_one_of_cyclic_four_dvd_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hnsum : ¬ ∃ x y : K, x ^ 2 + y ^ 2 = -1) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (h4 : 4 ∣ Module.finrank K L) :
    ¬ IsSquare (-1 : L) := by
  have hnsqK : ¬ IsSquare (-1 : K) := fun ⟨c, hc⟩ ↦
    hnsum ⟨c, 0, by linear_combination -hc⟩
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsqK
  have h2L : (2 : L) ≠ 0 := two_ne_zero_algebra hnsqK
  have fix_iff : ∀ z : L, σ z = z ↔ z ∈ Set.range (algebraMap K L) := fun z ↦ by
    constructor
    · intro hz
      have hbot : z ∈ (⊥ : IntermediateField K L) := by
        rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)]
        intro τ; obtain ⟨m, hm⟩ := hσ τ.1; change τ.1 z = z; rw [← hm]
        exact (IntermediateField.mem_fixedField_zpowers_iff σ z).mpr hz ⟨σ ^ m, ⟨m, rfl⟩⟩
      exact IntermediateField.mem_bot.mp hbot
    · rintro ⟨a, rfl⟩; exact σ.commutes a
  rintro ⟨i₀, hi₀⟩
  have hi2 : i₀ ^ 2 = -1 := by linear_combination -hi₀
  have hi0 : i₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hi2; exact one_ne_zero (neg_eq_zero.mp hi2.symm)
  have hσi_sq : (σ i₀) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
  have hσi_ne : σ i₀ ≠ i₀ := fun hfix ↦ by
    obtain ⟨c, hc⟩ := (fix_iff i₀).mp hfix
    exact hnsqK ⟨c, (algebraMap K L).injective
      (by rw [map_mul, hc, ← sq, hi2, map_neg, map_one])⟩
  have hσi : σ i₀ = -i₀ := by
    rcases mul_eq_zero.mp (by linear_combination hσi_sq - hi2 : (σ i₀ - i₀) * (σ i₀ + i₀) = 0)
      with hpos | hneg
    · exact False.elim (hσi_ne (sub_eq_zero.mp hpos))
    · exact eq_neg_of_add_eq_zero_left hneg
  obtain ⟨u, hu0, hu2, _⟩ := exists_mem_eigenspaceNeg_two_of_four_dvd_finrank h2K hσ h4
  have hσ2u : σ (σ u) = -u := by simpa [sq, AlgEquiv.mul_apply] using hu2
  have hσu0 : σ u ≠ 0 := fun h0 ↦ hu0 (σ.injective (h0.trans (map_zero σ).symm))
  let aL : L := (u ^ 2 + (σ u) ^ 2) / 2
  let bL : L := (u ^ 2 - (σ u) ^ 2) / (2 * i₀)
  let cL : L := (u * σ u) / i₀
  have ha_fix : σ aL = aL := by
    dsimp [aL]; rw [map_div₀, map_add, map_pow, map_pow, map_ofNat, hσ2u]; ring
  have hb_fix : σ bL = bL := by
    dsimp [bL]
    rw [map_div₀, map_sub, map_pow, map_pow, map_mul, map_ofNat, hσ2u, hσi]
    rw [div_eq_div_iff (mul_ne_zero h2L (neg_ne_zero.mpr hi0)) (mul_ne_zero h2L hi0)]; ring
  have hc_fix : σ cL = cL := by
    dsimp [cL]; rw [map_div₀, map_mul, hσ2u, hσi]
    rw [div_eq_div_iff (neg_ne_zero.mpr hi0) hi0]; ring
  obtain ⟨a, ha⟩ := (fix_iff aL).mp ha_fix
  obtain ⟨b, hb⟩ := (fix_iff bL).mp hb_fix
  obtain ⟨c, hc⟩ := (fix_iff cL).mp hc_fix
  have hcL0 : cL ≠ 0 := div_ne_zero (mul_ne_zero hu0 hσu0) hi0
  have hc0 : c ≠ 0 := fun h0 ↦ hcL0 (by rw [← hc, h0, map_zero])
  have hidL : aL ^ 2 + bL ^ 2 + cL ^ 2 = 0 := by
    dsimp [aL, bL, cL]
    rw [div_pow, div_pow, div_pow, mul_pow, hi2]
    field_simp [h2L]; ring
  have hidK : a ^ 2 + b ^ 2 + c ^ 2 = 0 := (algebraMap K L).injective (by
    rw [map_add, map_add, map_pow, map_pow, map_pow, ha, hb, hc, hidL, map_zero])
  exact hnsum ⟨a / c, b / c, by field_simp [hc0]; linear_combination hidK⟩

/-- **Section 5.2 Remark (general cyclic extension of $\mathbb{Q}_2$)**: for any cyclic Galois
extension $L / \mathbb{Q}_2$ of degree $n = 2^\alpha k$ ($\alpha \ge 2$, $k$ odd) with generator
$\sigma$, $-1$ is not a square in $L$, and the decompositions of $A^1$ (`Theorem B`), $A^i$
(`Corollary 4.4`), and $\mathrm{Alt}_{\mathbb{Q}_2}(L)$ (`\eqref{algebraic dcmpsn Alt L}`) hold. -/
theorem padicTwo_cyclic_decomp {L : Type*} [Field L] [Algebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L]
    [IsGalois ℚ_[2] L] {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank ℚ_[2] L = 2 ^ α * k) {σ : L ≃ₐ[ℚ_[2]] L}
    (hσ : ∀ τ : L ≃ₐ[ℚ_[2]] L, τ ∈ Subgroup.zpowers σ) :
    ¬ IsSquare (-1 : L) ∧ HasSkewSubspaceConstRankDecomp ℚ_[2] L σ α k ∧
      (∀ i β k', 2 ≤ β → Odd k' → orderOf (σ ^ i) = 2 ^ β * k' →
        HasSkewSubspacePowConstRankDecomp ℚ_[2] L σ i β k') ∧
      HasAltConstRankDecomp ℚ_[2] L σ := by
  have h2Q : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have h4 : 4 ∣ Module.finrank ℚ_[2] L := by
    rw [hn, show 2 ^ α = 4 * 2 ^ (α - 2) by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, Nat.add_sub_of_le hα], mul_assoc]
    exact dvd_mul_right 4 _
  have heven : Even (Module.finrank ℚ_[2] L) := even_iff_two_dvd.mpr (dvd_trans ⟨2, rfl⟩ h4)
  have hnsqL : ¬ IsSquare (-1 : L) :=
    not_isSquare_neg_one_of_cyclic_four_dvd_finrank not_exists_sq_add_sq_eq_neg_one_padicTwo hσ h4
  exact ⟨hnsqL, skewSubspace_decomp_of_not_isSquare_neg_one h2Q hα hk hn hσ hnsqL,
    fun i β k' hβ hk' hord ↦
      skewSubspace_pow_decomp_of_not_isSquare_neg_one h2Q hσ hnsqL hβ hk' hord,
    altSubmodule_decomp_of_not_isSquare_neg_one h2Q heven hσ hnsqL⟩

/-- **Section 5.2 Remark (`p = 2` unramified extension `padicUnramifiedExt 2 n`)**: for
$n = 2^\alpha k$ ($\alpha \ge 2$, $k$ odd), the degree-$n$ unramified extension $L$ of
$\mathbb{Q}_2$ with Frobenius generator $\sigma$ satisfies $\neg \mathrm{IsSquare}\;(-1 : L)$ and
the constant-rank decomposition `\eqref{algebraic dcmpsn Alt L}` of
$\mathrm{Alt}_{\mathbb{Q}_2}(L)$ (along with $A^1$ and $A^i$). -/
theorem padicTwo_unramifiedExt_decomp {n α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : n = 2 ^ α * k) :
    let L := padicUnramifiedExt 2 n; let σ := padicUnramifiedFrobenius 2 n
    Module.finrank ℚ_[2] L = n ∧ (∀ τ : L ≃ₐ[ℚ_[2]] L, τ ∈ Subgroup.zpowers σ) ∧
      ¬ IsSquare (-1 : L) ∧ HasSkewSubspaceConstRankDecomp ℚ_[2] L σ α k ∧
      (∀ i β k', 2 ≤ β → Odd k' → orderOf (σ ^ i) = 2 ^ β * k' →
        HasSkewSubspacePowConstRankDecomp ℚ_[2] L σ i β k') ∧
      HasAltConstRankDecomp ℚ_[2] L σ := by
  intro L σ
  have hn_pos : 0 < n := hn ▸ Nat.mul_pos (pow_pos two_pos α) hk.pos
  have hfin : Module.finrank ℚ_[2] L = n := TauCeti.finrank_unramifiedExtension hn_pos.ne'
  have hgen := forall_mem_zpowers_padicUnramifiedFrobenius 2 n
  obtain ⟨hnsqL, hA1, hAi, hAlt⟩ := padicTwo_cyclic_decomp hα hk (hfin.trans hn) hgen
  exact ⟨hfin, hgen, hnsqL, hA1, hAi, hAlt⟩

/-- **Existence of a cyclic degree-$n$ extension of $\mathbb{Q}_2$ admitting the full
`\eqref{algebraic dcmpsn Alt L}` constant-rank decomposition** ($n = 2^\alpha k$, $\alpha \ge 2$,
$k$ odd). -/
theorem exists_cyclic_padicTwo_altSubmodule_decomp {n α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : n = 2 ^ α * k) :
    ∃ (L : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]))
      (_ : FiniteDimensional ℚ_[2] L) (_ : IsGalois ℚ_[2] L) (σ : L ≃ₐ[ℚ_[2]] L),
      Module.finrank ℚ_[2] L = n ∧ (∀ τ : L ≃ₐ[ℚ_[2]] L, τ ∈ Subgroup.zpowers σ) ∧
      ¬ IsSquare (-1 : L) ∧ HasSkewSubspaceConstRankDecomp ℚ_[2] L σ α k ∧
      HasAltConstRankDecomp ℚ_[2] L σ := by
  obtain ⟨hfin, hgen, hnsqL, hA1, _, hAlt⟩ := padicTwo_unramifiedExt_decomp hα hk hn
  exact ⟨padicUnramifiedExt 2 n, inferInstance, inferInstance, padicUnramifiedFrobenius 2 n,
    hfin, hgen, hnsqL, hA1, hAlt⟩

end PadicTwoQuartic

end Papers.arxiv_2310_03340
