module

public import PaperLib.Data.Nat.PowGcd
public import PaperLib.InformationTheory.Coding.BCHBound
public import «Papers».arxiv_2306_14342.DefiningSet
public import Mathlib.FieldTheory.Finite.GaloisField

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, "New Euclidean and Hermitian
   Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances", arXiv:2306.14342 (v1),
   https://arxiv.org/abs/2306.14342. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.14342/README.md.
-/

/-!
# Euclidean and Hermitian Dual-Containing BCH Codes

This module formalizes Lemma 3.1, Theorem 3.1, Theorem 3.2, and Theorem 3.3 of Hao Chen, *"New
Euclidean and Hermitian Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances"*
(`arXiv:2306.14342v1`):

1. **Lemma 3.1**: closed-form $\gcd(q^a - 1, q^b - 1)$ and $\gcd(q^a + 1, q^b - 1)$ identities
   (`lemma_3_1_gcd_sub_sub`, `lemma_3_1_gcd_add_sub_even_odd`, `lemma_3_1_gcd_add_sub_odd_odd`,
   `lemma_3_1_gcd_add_sub_even_div`; `main.tex:106`).
2. **Theorem 3.1**: BCH construction of Euclidean and Hermitian dual-containing cyclic codes with
   defining set ${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1}$ (`theorem_3_1_euclidean`,
   `theorem_3_1_hermitian`; `main.tex:110-115`).
3. **Theorem 3.2 & Theorem 3.3**: dual-containing BCH codes of lengths $n = (q^m - 1)/\mu$ and
   $n = (q^{2m} - 1)/\mu$ (`theorem_3_2`, `theorem_3_3`), together with a compiling counterexample
   showing that the off-by-one $+1$ in the minimum distance bound of Theorem 3.3 fails at
   $q = 2, m = 3, \mu = 1, n = 63$ (`theorem_3_3_counterexample_galoisField_two_two`).
-/

public section

namespace Papers.arxiv_2306_14342

open Finset Module Polynomial TauCeti

/-! ### Lemma 3.1: Exponential GCD identities -/

section Lemma31

/-- **Lemma 3.1 (part 1)** (`main.tex:106`):
for natural numbers $q, a, b$, $\gcd(q^a - 1, q^b - 1) = q^{\gcd(a, b)} - 1$. -/
theorem lemma_3_1_gcd_sub_sub {q a b : ℕ} :
    Nat.gcd (q ^ a - 1) (q ^ b - 1) = q ^ Nat.gcd a b - 1 :=
  Nat.pow_sub_one_gcd_pow_sub_one q a b

/-- **Lemma 3.1 (part 2)** (`main.tex:106`):
if $q > 1$ is even and $b / \gcd(a, b)$ is odd, then $\gcd(q^a + 1, q^b - 1) = 1$. -/
theorem lemma_3_1_gcd_add_sub_even_odd {q a b : ℕ} (hq_gt1 : 1 < q) (hq : Even q)
    (hb : Odd (b / Nat.gcd a b)) :
    Nat.gcd (q ^ a + 1) (q ^ b - 1) = 1 := by
  have hb' : Odd (b / Nat.gcd b a) := by rwa [Nat.gcd_comm]
  have hq0 : 0 < q := by omega
  simp only [Nat.gcd_comm (q ^ a + 1),
    Nat.gcd_pow_sub_one_pow_add_one_of_odd_div hq0 hb', hq, ↓reduceIte]

/-- **Lemma 3.1 (part 3)** (`main.tex:106`):
if $q > 1$ is odd and $b / \gcd(a, b)$ is odd, then $\gcd(q^a + 1, q^b - 1) = 2$. -/
theorem lemma_3_1_gcd_add_sub_odd_odd {q a b : ℕ} (hq_gt1 : 1 < q) (hq : Odd q)
    (hb : Odd (b / Nat.gcd a b)) :
    Nat.gcd (q ^ a + 1) (q ^ b - 1) = 2 := by
  have hb' : Odd (b / Nat.gcd b a) := by rwa [Nat.gcd_comm]
  have hne : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hq0 : 0 < q := by omega
  simp only [Nat.gcd_comm (q ^ a + 1),
    Nat.gcd_pow_sub_one_pow_add_one_of_odd_div hq0 hb', hne, ↓reduceIte]

/-- **Lemma 3.1 (part 4)** (`main.tex:106`):
if $b / \gcd(a, b)$ is even, then $\gcd(q^a + 1, q^b - 1) = q^{\gcd(a, b)} + 1$. -/
theorem lemma_3_1_gcd_add_sub_even_div {q a b : ℕ} (hb : Even (b / Nat.gcd a b)) :
    Nat.gcd (q ^ a + 1) (q ^ b - 1) = q ^ Nat.gcd a b + 1 := by
  have hb' : Even (b / Nat.gcd b a) := by rwa [Nat.gcd_comm]
  rw [Nat.gcd_comm, Nat.gcd_pow_sub_one_pow_add_one_of_even_div q hb', Nat.gcd_comm]

end Lemma31

/-! ### Theorem 3.1: Dual-containing BCH codes from cyclotomic coset disjointness -/

noncomputable section Theorem31

private lemma one_le_hammingMinDist_of_ne_bot {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} (hne : C ≠ ⊥) :
    1 ≤ (C : Set (Fin n → F)).hammingMinDist := by
  have hne' : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun w ↦ by
      simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot w)
  change 1 ≤ (C.toAddSubgroup : Set (Fin n → F)).hammingMinDist
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v _ hv0 ↦ ?_
  have hi : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  rcases hi with ⟨i, hi0⟩
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩⟩

/-- **Theorem 3.1 (Euclidean part)** (`main.tex:110-115`):
if ${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1} \subseteq \mathbb{Z}/n\mathbb{Z}$ satisfies
${\bf T} \cap {\bf T}^{-1} = \emptyset$, then the cyclic code with defining set ${\bf T}$ is
Euclidean dual-containing and has minimum distance at least $\delta$ (and at least $\delta + 1$
when $(\delta \bmod n) \in {\bf T}$). -/
theorem theorem_3_1_euclidean (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {α : E} (hα : IsPrimitiveRoot α n) (δ : ℕ)
    (hdisj : Disjoint (bchDefiningSet n (Fintype.card F) δ)
      (negDefiningSet n (bchDefiningSet n (Fintype.card F) δ))) :
    let C := cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n (Fintype.card F) δ))
    IsEuclideanDualContaining C ∧
      δ ≤ (C : Set (Fin n → F)).hammingMinDist ∧
      ((δ : ZMod n) ∈ bchDefiningSet n (Fintype.card F) δ →
        δ + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) := by
  dsimp only
  have hT := isCyclotomicClosed_bchDefiningSet hcop δ
  have hdc : IsEuclideanDualContaining
      (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n (Fintype.card F) δ))) :=
    (isEuclideanDualContaining_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff F hcop hα hT).mpr hdisj
  have h0 : (0 : ZMod n) ∉ bchDefiningSet n (Fintype.card F) δ := by
    intro h0
    exact Finset.disjoint_left.mp hdisj h0 (mem_negDefiningSet_iff.mpr (by simpa using h0))
  have hcard_lt : (bchDefiningSet n (Fintype.card F) δ).card < n := by
    have hss : bchDefiningSet n (Fintype.card F) δ ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq ↦ h0 (heq ▸ Finset.mem_univ 0)⟩
    simpa [ZMod.card] using Finset.card_lt_card hss
  have hdeg_lt :
      (genPolyOfDefiningSet F α (bchDefiningSet n (Fintype.card F) δ)).natDegree < n := by
    rwa [natDegree_genPolyOfDefiningSet F hcop hα hT]
  have hdvd := genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hT
  refine ⟨hdc, ?_, fun hmemδ ↦ ?_⟩
  · by_cases hδ2 : 2 ≤ δ
    · refine le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero (b := 1) hα hδ2
        hdvd hdeg_lt fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hcast_eq : (α ^ (1 + j) : E) = α ^ ((1 + j : ℕ) : ZMod n).val := by
        rw [ZMod.val_natCast]
        conv_lhs => rw [← Nat.mod_add_div (1 + j) n]
        rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
      rw [hcast_eq, aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcop hα hT]
      exact natCast_mem_bchDefiningSet (by omega) (by omega)
    · have hδ_lt2 : δ < 2 := Nat.not_le.mp hδ2
      by_cases hδ0 : δ = 0
      · rw [hδ0]; exact Nat.zero_le _
      · have hδ1 : δ = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hδ_lt2) (Nat.pos_of_ne_zero hδ0)
        exact le_trans (le_of_eq hδ1) (one_le_hammingMinDist_of_ne_bot hdc.ne_bot)
  · have hδ2 : 2 ≤ δ := by
      rcases mem_bchDefiningSet_iff.mp hmemδ with ⟨i, hi, _⟩
      rw [Finset.mem_Ico] at hi
      omega
    refine le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero (b := 1) hα
      (by omega) hdvd hdeg_lt fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.add_sub_cancel] at hj
    have hcast_eq : (α ^ (1 + j) : E) = α ^ ((1 + j : ℕ) : ZMod n).val := by
      rw [ZMod.val_natCast]
      conv_lhs => rw [← Nat.mod_add_div (1 + j) n]
      rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    rw [hcast_eq, aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcop hα hT]
    by_cases hlt : 1 + j < δ
    · exact natCast_mem_bchDefiningSet (by omega) hlt
    · have heq : 1 + j = δ := by omega
      simpa [heq] using hmemδ

/-- **Theorem 3.1 (Hermitian part)** (`main.tex:110-115`):
over $F$ with $|F| = q^2$, if ${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1}$ satisfies
${\bf T} \cap {\bf T}^{-q} = \emptyset$, then the cyclic code with defining set ${\bf T}$ is
Hermitian dual-containing and has minimum distance at least $\delta$. -/
theorem theorem_3_1_hermitian (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (hq : Nat.card F = q ^ 2)
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n]
    (hcop : (q ^ 2).Coprime n) {α : E} (hα : IsPrimitiveRoot α n) (δ : ℕ)
    (hdisj : Disjoint (bchDefiningSet n (q ^ 2) δ)
      (negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ))) :
    let C := cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ))
    IsHermitianDualContaining q hq C ∧
      δ ≤ (C : Set (Fin n → F)).hammingMinDist := by
  dsimp only
  have hcardF : Fintype.card F = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hcopF : (Fintype.card F).Coprime n := hcardF ▸ hcop
  have hT := isCyclotomicClosed_bchDefiningSet hcop δ
  have hTF : IsCyclotomicClosed n (Fintype.card F) (bchDefiningSet n (q ^ 2) δ) := hcardF ▸ hT
  have hdc :=
    (isHermitianDualContaining_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff F hq hcop hα hT).mpr
      hdisj
  have h0 : (0 : ZMod n) ∉ bchDefiningSet n (q ^ 2) δ := by
    intro h0
    exact Finset.disjoint_left.mp hdisj h0
      (mem_negMulDefiningSet_iff.mpr ⟨0, h0, by simp⟩)
  have hcard_lt : (bchDefiningSet n (q ^ 2) δ).card < n := by
    have hss : bchDefiningSet n (q ^ 2) δ ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq ↦ h0 (heq ▸ Finset.mem_univ 0)⟩
    simpa [ZMod.card] using Finset.card_lt_card hss
  have hdeg_lt : (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ)).natDegree < n := by
    rwa [natDegree_genPolyOfDefiningSet F hcopF hα hTF]
  have hdvd := genPolyOfDefiningSet_dvd_X_pow_sub_one F hcopF hα hTF
  refine ⟨hdc, ?_⟩
  by_cases hδ2 : 2 ≤ δ
  · refine le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero (b := 1) hα hδ2 hdvd
      hdeg_lt fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hcast_eq : (α ^ (1 + j) : E) = α ^ ((1 + j : ℕ) : ZMod n).val := by
      rw [ZMod.val_natCast]
      conv_lhs => rw [← Nat.mod_add_div (1 + j) n]
      rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    rw [hcast_eq, aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcopF hα hTF]
    exact natCast_mem_bchDefiningSet (by omega) (by omega)
  · have hδ_lt2 : δ < 2 := Nat.not_le.mp hδ2
    by_cases hδ0 : δ = 0
    · rw [hδ0]; exact Nat.zero_le _
    · have hδ1 : δ = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hδ_lt2) (Nat.pos_of_ne_zero hδ0)
      exact le_trans (le_of_eq hδ1) (one_le_hammingMinDist_of_ne_bot hdc.ne_bot)

end Theorem31

/-! ### Theorems 3.2 and 3.3, and counterexample to the $+1$ bound in Theorem 3.3 -/

noncomputable section Theorem32And33

private lemma bch_euclidean_upper_bound {q m μ a b t : ℕ} (hq : 2 ≤ q) (hm : Odd m)
    (hμ_pos : 0 < μ) (ha : μ * a ≤ q ^ ((m + 1) / 2) - q)
    (hb : μ * (b + 1) ≤ q ^ ((m + 1) / 2) - q) (ht : t ≤ (m - 1) / 2) :
    μ * (a * q ^ t + b) < q ^ m - 1 := by
  have hhalf_pos : 1 ≤ (m + 1) / 2 := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hq_le_half : q ≤ q ^ ((m + 1) / 2) := by
    conv_lhs => rw [← pow_one q]
    exact Nat.pow_le_pow_right (by omega) hhalf_pos
  have hb' : μ * b + μ ≤ q ^ ((m + 1) / 2) - q := by
    simpa [Nat.mul_add, mul_one] using hb
  have hμ_le : μ ≤ q ^ ((m + 1) / 2) - q := by omega
  have hqt_le : q ^ t ≤ q ^ ((m - 1) / 2) := Nat.pow_le_pow_right (by omega) ht
  have hpow_prod : q ^ ((m + 1) / 2) * q ^ ((m - 1) / 2) = q ^ m := by
    rw [← pow_add]
    congr 1
    obtain ⟨k, rfl⟩ := hm
    omega
  have hstep1 : μ * a * q ^ t ≤ (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) :=
    Nat.mul_le_mul ha hqt_le
  have hstep2 : μ * b ≤ q ^ ((m + 1) / 2) - q - μ := by omega
  have h_expand :
      (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q - μ) < q ^ m - 1 := by
    have hq_half2_le : 1 ≤ q ^ ((m - 1) / 2) := Nat.one_le_pow _ _ (by omega)
    have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    have h_step : q ^ ((m + 1) / 2) = q * q ^ ((m - 1) / 2) := by
      rw [← pow_succ']
      congr 1
      obtain ⟨k, rfl⟩ := hm
      omega
    have h_lhs_le :
        (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q - μ) ≤
          (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q - 1) := by
      omega
    have h_mul_sub :
        (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) =
          q ^ m - q * q ^ ((m - 1) / 2) := by
      rw [Nat.sub_mul, hpow_prod]
    rw [h_mul_sub, h_step] at h_lhs_le
    have h1 : q * q ^ ((m - 1) / 2) ≤ q ^ m := by
      rw [← h_step, ← hpow_prod]
      exact Nat.le_mul_of_pos_right _ hq_half2_le
    omega
  calc μ * (a * q ^ t + b) = μ * a * q ^ t + μ * b := by ring
    _ ≤ (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q - μ) :=
      Nat.add_le_add hstep1 hstep2
    _ < q ^ m - 1 := h_expand

private lemma bch_hermitian_upper_bound {q m μ a b e : ℕ} (hq : 2 ≤ q)
    (hμ_pos : 0 < μ) (ha : μ * a ≤ q ^ m - 1) (hb : μ * (b + 1) ≤ q ^ m - 1) (he : e ≤ m) :
    μ * (a + b * q ^ e) < q ^ (2 * m) - 1 := by
  have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
  have hb' : μ * b + μ ≤ q ^ m - 1 := by
    simpa [Nat.mul_add, mul_one] using hb
  have hqe_le : q ^ e ≤ q ^ m := Nat.pow_le_pow_right (by omega) he
  have h_prod : (q ^ m - 1 - μ) * q ^ e ≤ (q ^ m - 1 - μ) * q ^ m :=
    Nat.mul_le_mul_left _ hqe_le
  have h_expand : (q ^ m - 1) + (q ^ m - 1 - μ) * q ^ m < q ^ (2 * m) - 1 := by
    have hsq : q ^ (2 * m) = q ^ m * q ^ m := by rw [← pow_add, two_mul]
    have hμ_le : μ ≤ q ^ m - 1 := by omega
    have hq2m_ge1 : 1 ≤ q ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
    zify [hqm_pos, hμ_le, hq2m_ge1] at hsq ⊢
    nlinarith
  calc μ * (a + b * q ^ e) = μ * a + (μ * b) * q ^ e := by ring
    _ ≤ (q ^ m - 1) + (q ^ m - 1 - μ) * q ^ m :=
      Nat.add_le_add ha ((Nat.mul_le_mul_right _ (by omega)).trans h_prod)
    _ < q ^ (2 * m) - 1 := h_expand

/-- **Theorem 3.2** (`main.tex:125`):
for a prime power $q$ (with $|F| = q$), odd $m \ge 1$, $\mu \mid q^m - 1$, $n = (q^m - 1)/\mu$, and
$\delta = (q^{(m+1)/2} - q)/\mu$, the BCH code ${\bf C} \subseteq {\bf F}_q^n$ with defining set
${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1}$ is Euclidean dual-containing with minimum distance
at least $\delta$ (and at least $\delta + 1$ whenever $\mu \mid q^{(m+1)/2} - q$); furthermore,
when $\delta \ge 2$, its Euclidean dual ${\bf C}^\perp$ has defining set containing
$\{0, 1, \dots, \delta\}$ and hence $d({\bf C}^\perp) \ge \delta + 2$. -/
theorem theorem_3_2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {q m μ : ℕ}
    (hq_card : Fintype.card F = q) (hm_odd : Odd m) (hm_pos : 0 < m)
    (hμ_dvd : μ ∣ q ^ m - 1) (hμ_pos : 0 < μ)
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {α : E} (hα : IsPrimitiveRoot α ((q ^ m - 1) / μ)) :
    let _ : NeZero ((q ^ m - 1) / μ) :=
      ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by
        have h1 : 1 < q := by rw [← hq_card]; exact Fintype.one_lt_card
        have h2 := Nat.one_lt_pow hm_pos.ne' h1
        omega) hμ_dvd) hμ_pos)⟩
    let n := (q ^ m - 1) / μ
    let δ := (q ^ ((m + 1) / 2) - q) / μ
    let C := cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n q δ))
    IsEuclideanDualContaining C ∧
      δ ≤ (C : Set (Fin n → F)).hammingMinDist ∧
      (μ ∣ q ^ ((m + 1) / 2) - q → δ + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) ∧
      (2 ≤ δ → δ + 2 ≤ (C.euclideanDual : Set (Fin n → F)).hammingMinDist) := by
  have hq_ge2 : 2 ≤ q := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hqm_gt : 1 < q ^ m := Nat.one_lt_pow hm_pos.ne' (by omega)
  have hn_pos : 0 < (q ^ m - 1) / μ := Nat.div_pos (Nat.le_of_dvd (by omega) hμ_dvd) hμ_pos
  have _ : NeZero ((q ^ m - 1) / μ) := ⟨hn_pos.ne'⟩
  dsimp only
  set n := (q ^ m - 1) / μ
  set δ := (q ^ ((m + 1) / 2) - q) / μ
  have hμn : μ * n = q ^ m - 1 := Nat.mul_div_cancel' hμ_dvd
  have hcop_full : q.Coprime (q ^ m - 1) := by
    refine (Nat.coprime_pow_left_iff hm_pos q (q ^ m - 1)).mp ?_
    rw [Nat.coprime_iff_gcd_eq_one]
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    have hg1 : Nat.gcd (q ^ m) (q ^ m - 1) ∣ q ^ m - (q ^ m - 1) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hdiff : q ^ m - (q ^ m - 1) = 1 := by omega
    rwa [hdiff] at hg1
  have hcop : q.Coprime n := hcop_full.coprime_dvd_right ⟨μ, by rw [mul_comm, hμn]⟩
  have hm_half_eq : 2 * ((m - 1) / 2) = m - 1 := by
    obtain ⟨s, rfl⟩ := hm_odd
    omega
  have hqm_one : (q : ZMod n) ^ m = 1 := by
    have hdvd_qm : n ∣ q ^ m - 1 := ⟨μ, by rw [mul_comm, hμn]⟩
    have hzero : ((q ^ m - 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_qm
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hzero
    exact hzero
  have hpow_mod : ∀ k : ℕ, (q : ZMod n) ^ k = (q : ZMod n) ^ (k % m) := fun k ↦ by
    conv_lhs => rw [← Nat.mod_add_div k m]
    rw [pow_add, pow_mul, hqm_one, one_pow, mul_one]
  have hno_cross : ∀ (u v : ℕ), 1 ≤ u → u ≤ δ → 1 ≤ v → v < δ →
      (u : ZMod n) ∉ negDefiningSet n (bchDefiningSet n q δ) := by
    intro u v _ _ _ _
    have hno_small : ∀ (a b t : ℕ), 1 ≤ a → a ≤ δ → 1 ≤ b → b < δ → t ≤ (m - 1) / 2 →
        (a : ZMod n) * (q : ZMod n) ^ t + (b : ZMod n) ≠ 0 := by
      intro a b t _ haδ _ hbδ ht hzero
      have hdiv : n ∣ a * q ^ t + b := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        exact hzero
      have hle_n : n ≤ a * q ^ t + b := Nat.le_of_dvd (by positivity) hdiv
      have hμδ : μ * δ ≤ q ^ ((m + 1) / 2) - q := Nat.mul_div_le _ _
      have h_upper : μ * (a * q ^ t + b) < μ * n := by
        rw [hμn]
        exact bch_euclidean_upper_bound hq_ge2 hm_odd hμ_pos
          ((Nat.mul_le_mul_left μ haδ).trans hμδ)
          ((Nat.mul_le_mul_left μ (by omega)).trans hμδ) ht
      exact Nat.not_lt_of_ge (Nat.mul_le_mul_left μ hle_n) h_upper
    intro hu_neg
    rw [mem_negDefiningSet_iff] at hu_neg
    rcases mem_bchDefiningSet_iff.mp hu_neg with ⟨w, hw, hyw⟩
    rw [Finset.mem_Ico] at hw
    rcases ZMod.mem_cyclotomicCoset.mp hyw with ⟨k, hyw_eq⟩
    set r := k % m
    have hr_lt : r < m := Nat.mod_lt _ hm_pos
    have hw_pos : 0 < w := by omega
    have hrel_mod : (u : ZMod n) + (w : ZMod n) * (q : ZMod n) ^ r = 0 := by
      have h1 : -(u : ZMod n) = (w : ZMod n) * (q : ZMod n) ^ r := by
        rw [← hpow_mod k]
        exact hyw_eq
      rw [← h1, add_neg_cancel]
    by_cases ht_small : r ≤ (m - 1) / 2
    · have hflip : (w : ZMod n) * (q : ZMod n) ^ r + (u : ZMod n) = 0 := by
        rw [add_comm, hrel_mod]
      by_cases hu_lt : u < δ
      · exact hno_small w u r hw_pos hw.2.le ‹1 ≤ u› hu_lt ht_small hflip
      · have hueq : u = δ := by omega
        subst hueq
        have hdiv : n ∣ w * q ^ r + δ := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          exact hflip
        have hle_n : n ≤ w * q ^ r + δ := Nat.le_of_dvd (by positivity) hdiv
        have hμδ : μ * δ ≤ q ^ ((m + 1) / 2) - q := Nat.mul_div_le _ _
        have h_upper : μ * (w * q ^ r + δ) < μ * n := by
          rw [hμn]
          have hhalf_pos : 1 ≤ (m + 1) / 2 := by omega
          have hq_le_half : q ≤ q ^ ((m + 1) / 2) := by
            conv_lhs => rw [← pow_one q]
            exact Nat.pow_le_pow_right (by omega) hhalf_pos
          have hw' : μ * w + μ ≤ q ^ ((m + 1) / 2) - q := by
            simpa [Nat.mul_add, mul_one] using
              (Nat.mul_le_mul_left μ (show w + 1 ≤ δ from hw.2)).trans hμδ
          have hμ_le : μ ≤ q ^ ((m + 1) / 2) - q := by omega
          have hqr_le : q ^ r ≤ q ^ ((m - 1) / 2) := Nat.pow_le_pow_right (by omega) ht_small
          have hpow_prod : q ^ ((m + 1) / 2) * q ^ ((m - 1) / 2) = q ^ m := by
            rw [← pow_add]
            congr 1
            obtain ⟨s, rfl⟩ := hm_odd
            omega
          have hstep1 : μ * w * q ^ r ≤ (q ^ ((m + 1) / 2) - q - μ) * q ^ ((m - 1) / 2) :=
            Nat.mul_le_mul (by omega) hqr_le
          have h_expand :
              (q ^ ((m + 1) / 2) - q - μ) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q) <
                q ^ m - 1 := by
            have hq2_ge1 : 1 ≤ q ^ ((m - 1) / 2) := Nat.one_le_pow _ _ (by omega)
            have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
            have h_step : q ^ ((m + 1) / 2) = q * q ^ ((m - 1) / 2) := by
              rw [← pow_succ']
              congr 1
              obtain ⟨k, rfl⟩ := hm_odd
              omega
            have hμ_le_half : μ ≤ q ^ ((m + 1) / 2) - q := by omega
            have h_lhs_eq :
                (q ^ ((m + 1) / 2) - q - μ) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q) =
                  q ^ m - μ * q ^ ((m - 1) / 2) - q := by
              have hm1 :
                  (q ^ ((m + 1) / 2) - q - μ) * q ^ ((m - 1) / 2) =
                    q ^ m - q * q ^ ((m - 1) / 2) - μ * q ^ ((m - 1) / 2) := by
                rw [Nat.sub_mul, Nat.sub_mul, hpow_prod]
              have h_le1 : q * q ^ ((m - 1) / 2) ≤ q ^ m := by
                rw [← h_step, ← hpow_prod]
                exact Nat.le_mul_of_pos_right _ hq2_ge1
              have h_le2 : μ * q ^ ((m - 1) / 2) ≤ q ^ m - q * q ^ ((m - 1) / 2) := by
                have h_tmp : μ * q ^ ((m - 1) / 2) ≤ (q ^ ((m + 1) / 2) - q) * q ^ ((m - 1) / 2) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.sub_mul, hpow_prod] at h_tmp
                exact h_tmp
              omega
            have h1 : 1 ≤ μ * q ^ ((m - 1) / 2) := Nat.mul_pos hμ_pos hq2_ge1
            omega
          calc μ * (w * q ^ r + δ) = μ * w * q ^ r + μ * δ := by ring
            _ ≤ (q ^ ((m + 1) / 2) - q - μ) * q ^ ((m - 1) / 2) + (q ^ ((m + 1) / 2) - q) :=
                Nat.add_le_add hstep1 hμδ
            _ < q ^ m - 1 := h_expand
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left μ hle_n) h_upper
    · have hflip : (u : ZMod n) * (q : ZMod n) ^ (m - r) + (w : ZMod n) = 0 := by
        have h1 :
            ((u : ZMod n) + (w : ZMod n) * (q : ZMod n) ^ r) * (q : ZMod n) ^ (m - r) = 0 := by
          rw [hrel_mod, zero_mul]
        calc (u : ZMod n) * (q : ZMod n) ^ (m - r) + (w : ZMod n) =
              (u : ZMod n) * (q : ZMod n) ^ (m - r) + (w : ZMod n) * (q : ZMod n) ^ m := by
                rw [hqm_one, mul_one]
          _ = ((u : ZMod n) + (w : ZMod n) * (q : ZMod n) ^ r) * (q : ZMod n) ^ (m - r) := by
                rw [add_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hr_lt.le]
          _ = 0 := h1
      have ht_flip : m - r ≤ (m - 1) / 2 := by omega
      exact hno_small u w (m - r) ‹1 ≤ u› ‹u ≤ δ› hw_pos hw.2 ht_flip hflip
  have hdisj : Disjoint (bchDefiningSet n q δ) (negDefiningSet n (bchDefiningSet n q δ)) := by
    rw [Finset.disjoint_left]
    intro x hx hxneg
    rcases mem_bchDefiningSet_iff.mp hx with ⟨u, hu, hxu⟩
    rw [Finset.mem_Ico] at hu
    have hcos_closed : IsCyclotomicClosed n q (negDefiningSet n (bchDefiningSet n q δ)) :=
      (isCyclotomicClosed_bchDefiningSet hcop δ).negDefiningSet
    have hu_in_neg : (u : ZMod n) ∈ negDefiningSet n (bchDefiningSet n q δ) :=
      (isCyclotomicClosed_iff.mp hcos_closed) x hxneg ((ZMod.mem_cyclotomicCoset_comm hcop).mp hxu)
    exact hno_cross u 1 hu.1 hu.2.le le_rfl (by omega) hu_in_neg
  have h31 := theorem_3_1_euclidean F (hq_card.symm ▸ hcop) hα δ (hq_card.symm ▸ hdisj)
  dsimp only at h31
  have hC_eq :
      cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n (Fintype.card F) δ)) =
        cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n q δ)) := by
    simp [hq_card]
  rw [hC_eq] at h31
  refine ⟨h31.1, h31.2.1, ?_, ?_⟩
  · intro hμ_half
    rcases eq_or_ne m 1 with hm_eq1 | hm_ne1
    · have hδ0 : δ = 0 := by dsimp [δ]; rw [hm_eq1]; simp
      calc δ + 1 = 1 := by rw [hδ0]
        _ ≤ (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n q δ)) :
          Set (Fin n → F)).hammingMinDist := one_le_hammingMinDist_of_ne_bot h31.1.ne_bot
    have hm_ge3 : 3 ≤ m := by obtain ⟨s, rfl⟩ := hm_odd; omega
    have hcop_qμ : q.Coprime μ := hcop_full.coprime_dvd_right hμ_dvd
    by_cases hδ2 : 2 ≤ δ
    · refine h31.2.2 ?_
      have h1 : q ^ ((m + 1) / 2) = q * q ^ ((m + 1) / 2 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hq_sub : q ^ ((m + 1) / 2) - q = q * (q ^ ((m + 1) / 2 - 1) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← h1]
      obtain ⟨c, hc⟩ := hμ_half
      obtain ⟨k, rfl⟩ :=
        hcop_qμ.dvd_of_dvd_mul_left ⟨q ^ ((m + 1) / 2 - 1) - 1, hc.symm.trans hq_sub⟩
      have hδ_eq : δ = q * k := by
        dsimp only [δ]
        rw [hc, show μ * (q * k) = (q * k) * μ by ring, Nat.mul_div_cancel _ hμ_pos]
      have hk_pos : 1 ≤ k := by
        rcases eq_zero_or_pos k with rfl | hk0
        · simp [hδ_eq] at hδ2
        · exact hk0
      have hk_lt : k < δ := by nlinarith
      rw [mem_bchDefiningSet_iff]
      refine ⟨k, Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩, ZMod.mem_cyclotomicCoset.mpr ⟨1, ?_⟩⟩
      rw [pow_one, ← Nat.cast_mul, hq_card, mul_comm, ← hδ_eq]
    · have h1 : q ^ ((m + 1) / 2) = q * q ^ ((m + 1) / 2 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hq_sub : q ^ ((m + 1) / 2) - q = q * (q ^ ((m + 1) / 2 - 1) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← h1]
      obtain ⟨c, hc⟩ := hμ_half
      have hμ_dvd_sub : μ ∣ q ^ ((m + 1) / 2 - 1) - 1 := by
        have hdvd_mul : μ ∣ q * (q ^ ((m + 1) / 2 - 1) - 1) := ⟨c, by rw [← hq_sub, hc]⟩
        exact hcop_qμ.symm.dvd_of_dvd_mul_left hdvd_mul
      have hsub_pos : 0 < q ^ ((m + 1) / 2 - 1) - 1 := by
        have hlt : 1 < q ^ ((m + 1) / 2 - 1) := Nat.one_lt_pow (by omega) (by omega)
        omega
      have hμ_le_sub : μ ≤ q ^ ((m + 1) / 2 - 1) - 1 := Nat.le_of_dvd hsub_pos hμ_dvd_sub
      have hμδ_eq : μ * δ = q * (q ^ ((m + 1) / 2 - 1) - 1) := by
        dsimp only [δ]
        rw [Nat.mul_div_cancel' ⟨c, hc⟩, hq_sub]
      have h2_le_δ : 2 ≤ δ := by
        have hq_mul_ge : μ * 2 ≤ μ * δ := by
          rw [hμδ_eq, mul_comm μ 2]
          exact Nat.mul_le_mul hq_ge2 hμ_le_sub
        exact Nat.le_of_mul_le_mul_left hq_mul_ge hμ_pos
      exact absurd h2_le_δ hδ2
  · intro hδ2
    have hcopF : (Fintype.card F).Coprime n := hq_card ▸ hcop
    have hT := isCyclotomicClosed_bchDefiningSet hcop δ
    have hTF : IsCyclotomicClosed n (Fintype.card F) (bchDefiningSet n q δ) := hq_card ▸ hT
    have hdual_ne :
        (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n q δ))).euclideanDual ≠
          ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_add_finrank_euclideanDual
        (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n q δ)))
      rw [hbot, finrank_bot, add_zero, Fintype.card_fin,
        finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcopF hα hTF] at hdim
      have h0 : (0 : ZMod n) ∉ bchDefiningSet n q δ := by
        intro h0
        exact Finset.disjoint_left.mp hdisj h0 (mem_negDefiningSet_iff.mpr (by simpa using h0))
      have hcard_lt : (bchDefiningSet n q δ).card < n := by
        have hss : bchDefiningSet n q δ ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
            fun heq ↦ h0 (heq ▸ Finset.mem_univ 0)⟩
        simpa [ZMod.card] using Finset.card_lt_card hss
      have h1_mem : ((1 : ℕ) : ZMod n) ∈ bchDefiningSet n q δ :=
        natCast_mem_bchDefiningSet (n := n) (l := q) (δ := δ) le_rfl (by omega)
      have h_pos_card : 1 ≤ (bchDefiningSet n q δ).card :=
        Finset.card_pos.mpr ⟨((1 : ℕ) : ZMod n), h1_mem⟩
      omega
    have hdual_ne' :
        ((cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α (bchDefiningSet n q δ))).euclideanDual).toAddSubgroup ≠
          ⊥ := fun hbot ↦
      hdual_ne (Submodule.ext fun w ↦ by
        simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot w)
    change δ + 2 ≤
      (((cyclicCodeOfGenPoly n
        (genPolyOfDefiningSet F α (bchDefiningSet n q δ))).euclideanDual).toAddSubgroup :
        Set (Fin n → F)).hammingMinDist
    refine (Set.le_hammingMinDist_iff_hammingNorm hdual_ne').mpr fun v hv hv0 ↦ ?_
    have hv' :
        v ∈ (cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α (bchDefiningSet n q δ))).euclideanDual :=
      hv
    rw [euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcopF hα hTF,
      mem_cyclicCodeOfGenPoly] at hv'
    obtain ⟨p, hp⟩ := hv'
    refine add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero (b := 0) (m := δ + 1) hα
      hv0 fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_in_neg_compl :
        (j : ZMod n) ∈ negDefiningSet n (bchDefiningSet n q δ)ᶜ := by
      rw [mem_negDefiningSet_iff, Finset.mem_compl]
      intro hmem
      have hneg_in : (j : ZMod n) ∈ negDefiningSet n (bchDefiningSet n q δ) :=
        mem_negDefiningSet_iff.mpr (by simpa using hmem)
      rcases eq_or_ne j 0 with rfl | hj0
      · exact Finset.disjoint_left.mp hdisj (by simpa using hmem) hneg_in
      · exact hno_cross j 1 (Nat.pos_of_ne_zero hj0) (by omega) le_rfl (by omega) hneg_in
    have hroot := (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcopF hα
      ((hTF.compl hcopF).negDefiningSet) (j : ZMod n)).mpr hj_in_neg_compl
    have hpow_eq : (α ^ (0 + j) : E) = α ^ (j : ZMod n).val := by
      rw [zero_add, ZMod.val_natCast]
      conv_lhs => rw [← Nat.mod_add_div j n]
      rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    rw [hpow_eq, hp, map_mul, hroot, zero_mul]

/-- **Theorem 3.3 (and dual distance bound)** (`main.tex:131`):
for a prime power $q$ (with $|F| = q^2$), integer $m \ge 1$, $\mu \mid q^{2m} - 1$,
$n = (q^{2m} - 1)/\mu$, and $\delta = (q^m - 1)/\mu$, the BCH code
${\bf C} \subseteq {\bf F}_{q^2}^n$ with defining set
${\bf T} = C_1 \cup \cdots \cup C_{\delta - 1}$ (using $q^2$-cyclotomic cosets) is Hermitian
dual-containing with $d({\bf C}) \ge \delta$; furthermore, when $\delta \ge 2$, its Hermitian dual
${\bf C}^{\perp_H}$ has defining set containing $\{0, 1, \dots, \delta\}$ and hence
$d({\bf C}^{\perp_H}) \ge \delta + 2$. -/
theorem theorem_3_3 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {q m μ : ℕ}
    (hq : Nat.card F = q ^ 2) (hm_pos : 0 < m)
    (hμ_dvd : μ ∣ q ^ (2 * m) - 1) (hμ_pos : 0 < μ)
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {α : E} (hα : IsPrimitiveRoot α ((q ^ (2 * m) - 1) / μ)) :
    let _ : NeZero ((q ^ (2 * m) - 1) / μ) :=
      ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by
        have h1 := FiniteField.one_lt_of_natCard_eq_sq hq
        have h2 := Nat.one_lt_pow (by omega : 2 * m ≠ 0) h1
        omega) hμ_dvd) hμ_pos)⟩
    let n := (q ^ (2 * m) - 1) / μ
    let δ := (q ^ m - 1) / μ
    let C := cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ))
    IsHermitianDualContaining q hq C ∧
      δ ≤ (C : Set (Fin n → F)).hammingMinDist ∧
      (2 ≤ δ → δ + 2 ≤ (C.hermitianDual q hq : Set (Fin n → F)).hammingMinDist) := by
  have hq_gt1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hq2m_gt : 1 < q ^ (2 * m) := Nat.one_lt_pow (by omega) hq_gt1
  have hn_pos : 0 < (q ^ (2 * m) - 1) / μ := Nat.div_pos (Nat.le_of_dvd (by omega) hμ_dvd) hμ_pos
  have _ : NeZero ((q ^ (2 * m) - 1) / μ) := ⟨hn_pos.ne'⟩
  dsimp only
  set n := (q ^ (2 * m) - 1) / μ
  set δ := (q ^ m - 1) / μ
  have hμn : μ * n = q ^ (2 * m) - 1 := Nat.mul_div_cancel' hμ_dvd
  have hcop_q : q.Coprime n := by
    have hcop_full : q.Coprime (q ^ (2 * m) - 1) := by
      refine (Nat.coprime_pow_left_iff (by omega : 0 < 2 * m) q (q ^ (2 * m) - 1)).mp ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      refine Nat.dvd_antisymm ?_ (one_dvd _)
      have hg1 : Nat.gcd (q ^ (2 * m)) (q ^ (2 * m) - 1) ∣ q ^ (2 * m) - (q ^ (2 * m) - 1) :=
        Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hdiff : q ^ (2 * m) - (q ^ (2 * m) - 1) = 1 := by omega
      rwa [hdiff] at hg1
    exact hcop_full.coprime_dvd_right ⟨μ, by simpa [mul_comm] using hμn.symm⟩
  have hcop : (q ^ 2).Coprime n := hcop_q.pow_left 2
  have hq2m_one' : (q : ZMod n) ^ (2 * m) = 1 := by
    have hdvd_qm : n ∣ q ^ (2 * m) - 1 := ⟨μ, by simpa [mul_comm] using hμn.symm⟩
    have hzero : ((q ^ (2 * m) - 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_qm
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hzero
    exact hzero
  have hq2m_one : ((q ^ 2 : ℕ) : ZMod n) ^ m = 1 := by
    push_cast
    rw [← pow_mul]
    exact hq2m_one'
  have hpow_mod : ∀ k : ℕ, ((q ^ 2 : ℕ) : ZMod n) ^ k = ((q ^ 2 : ℕ) : ZMod n) ^ (k % m) :=
    fun k ↦ by
      conv_lhs => rw [← Nat.mod_add_div k m]
      rw [pow_add, pow_mul, hq2m_one, one_pow, mul_one]
  have hno_cross : ∀ (k u : ℕ), 1 ≤ k → k ≤ δ → 1 ≤ u → u < δ →
      (k : ZMod n) ∉ negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ) := by
    intro k u hk1 hkδ hu1 huδ hk_mem
    rcases mem_negMulDefiningSet_iff.mp hk_mem with ⟨y, hy, hyk⟩
    rcases mem_bchDefiningSet_iff.mp hy with ⟨v, hv, hyv⟩
    rw [Finset.mem_Ico] at hv
    rcases ZMod.mem_cyclotomicCoset.mp hyv with ⟨t, rfl⟩
    set r := t % m
    have hr_lt : r < m := Nat.mod_lt _ hm_pos
    have hv_pos : 0 < v := by omega
    have hrel : (k : ZMod n) + (v : ZMod n) * (q : ZMod n) ^ (2 * r + 1) = 0 := by
      have h1 : -(q : ZMod n) * ((v : ZMod n) * ((q ^ 2 : ℕ) : ZMod n) ^ r) = (k : ZMod n) := by
        rw [← hpow_mod t]
        exact hyk
      have h2 : (q : ZMod n) * ((v : ZMod n) * ((q ^ 2 : ℕ) : ZMod n) ^ r) =
          (v : ZMod n) * (q : ZMod n) ^ (2 * r + 1) := by
        push_cast
        rw [← pow_mul, pow_succ', mul_left_comm]
      rw [← h1, neg_mul, h2, neg_add_cancel]
    have hμδ : μ * δ ≤ q ^ m - 1 := Nat.mul_div_le _ _
    have hno_odd : ∀ (a b e : ℕ), 1 ≤ a → a ≤ δ → 1 ≤ b → b < δ → Odd e → e ≤ m →
        (a : ZMod n) + (b : ZMod n) * (q : ZMod n) ^ e ≠ 0 := by
      intro a b e ha1 haδ hb1 hbδ _ he_le hzero
      have hdiv : n ∣ a + b * q ^ e := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        exact hzero
      have hle_n : n ≤ a + b * q ^ e := Nat.le_of_dvd (by positivity) hdiv
      have h_upper : μ * (a + b * q ^ e) < μ * n := by
        rw [hμn]
        exact bch_hermitian_upper_bound (by omega) hμ_pos
          ((Nat.mul_le_mul_left μ haδ).trans hμδ)
          ((Nat.mul_le_mul_left μ (by omega)).trans hμδ) he_le
      exact Nat.not_lt_of_ge (Nat.mul_le_mul_left μ hle_n) h_upper
    by_cases hle_m : 2 * r + 1 ≤ m
    · exact hno_odd k v (2 * r + 1) hk1 hkδ hv_pos hv.2 ⟨r, rfl⟩ hle_m hrel
    · have h_odd' : Odd (2 * m - (2 * r + 1)) := ⟨m - r - 1, by omega⟩
      have hflip : (v : ZMod n) + (k : ZMod n) * (q : ZMod n) ^ (2 * m - (2 * r + 1)) = 0 := by
        have h1 : ((k : ZMod n) + (v : ZMod n) * (q : ZMod n) ^ (2 * r + 1)) *
            (q : ZMod n) ^ (2 * m - (2 * r + 1)) = 0 := by rw [hrel, zero_mul]
        calc (v : ZMod n) + (k : ZMod n) * (q : ZMod n) ^ (2 * m - (2 * r + 1)) =
              (k : ZMod n) * (q : ZMod n) ^ (2 * m - (2 * r + 1)) +
                (v : ZMod n) * (q : ZMod n) ^ (2 * m) := by rw [hq2m_one', mul_one, add_comm]
          _ = ((k : ZMod n) + (v : ZMod n) * (q : ZMod n) ^ (2 * r + 1)) *
                (q : ZMod n) ^ (2 * m - (2 * r + 1)) := by
              rw [add_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
          _ = 0 := h1
      by_cases hk_lt : k < δ
      · exact hno_odd v k (2 * m - (2 * r + 1)) hv_pos hv.2.le hk1 hk_lt h_odd' (by omega) hflip
      · have hkeq : k = δ := by omega
        subst hkeq
        exfalso
        have hdiv : n ∣ v + δ * q ^ (2 * m - (2 * r + 1)) := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          exact hflip
        have hle_n : n ≤ v + δ * q ^ (2 * m - (2 * r + 1)) := Nat.le_of_dvd (by positivity) hdiv
        have h_upper : μ * (v + δ * q ^ (2 * m - (2 * r + 1))) < μ * n := by
          rw [hμn]
          have hq_pos : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
          have hqm_2 : 2 * m - (2 * r + 1) < m := by omega
          have hle_q : q ^ (2 * m - (2 * r + 1)) ≤ q ^ (m - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hsub_lt : (q ^ m - 1) * q ^ (m - 1) + (q ^ m - 1) < q ^ (2 * m) - 1 := by
            have h1 : q ^ (m - 1) * q = q ^ m := by
              rw [← pow_succ, Nat.sub_add_cancel hm_pos]
            have h2 : q ^ (2 * m) = q ^ m * q ^ m := by rw [← pow_add, two_mul]
            have hq1 : q ^ (m - 1) * 2 ≤ q ^ m := by
              rw [← h1]
              exact Nat.mul_le_mul_left _ hq_gt1
            have hq2m_ge : 1 ≤ q ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
            have hqm1_ge : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
            zify [hq_pos, hq2m_ge, hqm1_ge] at h1 h2 hq1 ⊢
            nlinarith [show (0 : ℤ) ≤ ((q ^ (m - 1) : ℕ) : ℤ) - 1 by omega,
              show (0 : ℤ) ≤ ((q ^ m : ℕ) : ℤ) - 1 by omega]
          calc μ * (v + δ * q ^ (2 * m - (2 * r + 1)))
              = μ * v + (μ * δ) * q ^ (2 * m - (2 * r + 1)) := by ring
            _ ≤ (q ^ m - 1) + (q ^ m - 1) * q ^ (m - 1) :=
                Nat.add_le_add ((Nat.mul_le_mul_left μ hv.2.le).trans hμδ)
                  (Nat.mul_le_mul hμδ hle_q)
            _ < q ^ (2 * m) - 1 := by linarith
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left μ hle_n) h_upper
  have hdisj : Disjoint (bchDefiningSet n (q ^ 2) δ)
      (negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ)) := by
    rw [Finset.disjoint_left]
    intro x hx hxneg
    rcases mem_bchDefiningSet_iff.mp hx with ⟨k, hk, hxk⟩
    rw [Finset.mem_Ico] at hk
    have hcos_closed : IsCyclotomicClosed n (q ^ 2)
        (negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ)) :=
      (isCyclotomicClosed_bchDefiningSet hcop δ).negMulDefiningSet q
    have hk_in_neg : (k : ZMod n) ∈ negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ) :=
      (isCyclotomicClosed_iff.mp hcos_closed x hxneg) ((ZMod.mem_cyclotomicCoset_comm hcop).mp hxk)
    by_cases hδ2 : 2 ≤ δ
    · exact hno_cross k 1 hk.1 (by omega) le_rfl (by omega) hk_in_neg
    · omega
  have h31 := theorem_3_1_hermitian F hq hcop hα δ hdisj
  dsimp only at h31
  have hcardF : Fintype.card F = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hcopF : (Fintype.card F).Coprime n := hcardF ▸ hcop
  have hT := isCyclotomicClosed_bchDefiningSet hcop δ
  have hTF : IsCyclotomicClosed n (Fintype.card F) (bchDefiningSet n (q ^ 2) δ) := hcardF ▸ hT
  refine ⟨h31.1, h31.2, ?_⟩
  · intro hδ2
    have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    have hprime_fact : Fact (Nat.Prime (ringChar F)) := ⟨hprime⟩
    have hq_pow_char : ∃ r : ℕ, q = (ringChar F) ^ r := by
      obtain ⟨k, _, hk⟩ := FiniteField.card F (ringChar F)
      rw [hcardF] at hk
      have hdvd_pow : q ∣ (ringChar F) ^ (k : ℕ) := ⟨q, by linarith [sq q]⟩
      rcases (Nat.dvd_prime_pow hprime).mp hdvd_pow with ⟨r, _, hr⟩
      exact ⟨r, hr⟩
    have hcharE : CharP E (ringChar F) := charP_of_injective_algebraMap (algebraMap F E).injective _
    have hfro_add : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := by
      obtain ⟨r, hr⟩ := hq_pow_char
      intro x y
      rw [hr]
      have h1 : ∀ a b : E, (a + b) ^ ringChar F = a ^ ringChar F + b ^ ringChar F :=
        fun a b ↦ add_pow_char a b (ringChar F)
      clear hr
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, h1]
    have hfro_sum : ∀ (s : Finset (Fin n)) (f : Fin n → E),
        (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [FiniteField.ne_zero_of_natCard_eq_sq hq]
      | insert a s ha ih => rw [Finset.sum_insert ha, hfro_add, ih, Finset.sum_insert ha]
    have hdual_ne :
        (cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ))).hermitianDual q hq ≠ ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_add_finrank_hermitianDual hq
        (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ)))
      rw [hbot, finrank_bot, add_zero, Fintype.card_fin,
        finrank_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcopF hα hTF] at hdim
      have h0 : (0 : ZMod n) ∉ bchDefiningSet n (q ^ 2) δ := by
        intro h0
        exact Finset.disjoint_left.mp hdisj h0 (mem_negMulDefiningSet_iff.mpr ⟨0, h0, by simp⟩)
      have hcard_lt : (bchDefiningSet n (q ^ 2) δ).card < n := by
        have hss : bchDefiningSet n (q ^ 2) δ ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
            fun heq ↦ h0 (heq ▸ Finset.mem_univ 0)⟩
        simpa [ZMod.card] using Finset.card_lt_card hss
      have h1_mem : ((1 : ℕ) : ZMod n) ∈ bchDefiningSet n (q ^ 2) δ :=
        natCast_mem_bchDefiningSet (n := n) (l := q ^ 2) (δ := δ) le_rfl (by omega)
      have h_pos_card : 1 ≤ (bchDefiningSet n (q ^ 2) δ).card :=
        Finset.card_pos.mpr ⟨((1 : ℕ) : ZMod n), h1_mem⟩
      omega
    have hdual_ne' :
        ((cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α
            (bchDefiningSet n (q ^ 2) δ))).hermitianDual q hq).toAddSubgroup ≠ ⊥ := fun hbot ↦
      hdual_ne (Submodule.ext fun w ↦ by
        simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot w)
    change δ + 2 ≤
      (((cyclicCodeOfGenPoly n
        (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ))).hermitianDual q hq).toAddSubgroup :
        Set (Fin n → F)).hammingMinDist
    refine (Set.le_hammingMinDist_iff_hammingNorm hdual_ne').mpr fun v hv hv0 ↦ ?_
    have hv' :
        v ∈ (cyclicCodeOfGenPoly n
          (genPolyOfDefiningSet F α (bchDefiningSet n (q ^ 2) δ))).hermitianDual q hq := hv
    have hvq_mem :
        (fun i ↦ v i ^ q) ∈
          cyclicCodeOfGenPoly n
            (genPolyOfDefiningSet F α (negDefiningSet n (bchDefiningSet n (q ^ 2) δ)ᶜ)) := by
      rw [← euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcopF hα hTF,
        ← mem_qPowerCode_iff (hq := hq), ← hermitianDual_eq_qPowerCode_euclideanDual hq]
      exact hv'
    rw [mem_cyclicCodeOfGenPoly] at hvq_mem
    obtain ⟨p, hp⟩ := hvq_mem
    refine add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero (b := 0) (m := δ + 1) hα
      hv0 fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_not_neg : (j : ZMod n) ∉ negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ) := by
      rcases eq_zero_or_pos j with rfl | hj_pos
      · intro h0_mem
        rcases mem_negMulDefiningSet_iff.mp h0_mem with ⟨y, hy, hy0⟩
        have hu : IsUnit (-(q : ZMod n)) := ((ZMod.isUnit_iff_coprime q n).mpr hcop_q).neg
        have hy_zero : y = 0 := hu.mul_right_eq_zero.mp (by simpa using hy0)
        subst hy_zero
        exact Finset.disjoint_left.mp hdisj hy
          (mem_negMulDefiningSet_iff.mpr ⟨0, hy, by simp⟩)
      · exact hno_cross j 1 hj_pos (by omega) le_rfl (by omega)
    have hqj_compl : (-(q : ZMod n) * (j : ZMod n)) ∈ (bchDefiningSet n (q ^ 2) δ)ᶜ := by
      rw [Finset.mem_compl]
      intro hmem
      have h_q2j : ((q ^ 2 : ℕ) : ZMod n) * (j : ZMod n) ∈
          negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ) :=
        mem_negMulDefiningSet_iff.mpr ⟨-(q : ZMod n) * (j : ZMod n), hmem, by push_cast; ring⟩
      have hclosed := isCyclotomicClosed_iff.mp
        ((isCyclotomicClosed_bchDefiningSet hcop δ).negMulDefiningSet q)
        (((q ^ 2 : ℕ) : ZMod n) * (j : ZMod n)) h_q2j
      have h_j_in_neg : (j : ZMod n) ∈ negMulDefiningSet n q (bchDefiningSet n (q ^ 2) δ) := by
        have hmem_s := hclosed (ZMod.mem_cyclotomicCoset.mpr ⟨m - 1, rfl⟩)
        have heq_s : (((q ^ 2 : ℕ) : ZMod n) * (j : ZMod n)) * ((q ^ 2 : ℕ) : ZMod n) ^ (m - 1) =
            (j : ZMod n) := by
          calc (((q ^ 2 : ℕ) : ZMod n) * (j : ZMod n)) * ((q ^ 2 : ℕ) : ZMod n) ^ (m - 1) =
                (j : ZMod n) * ((q ^ 2 : ℕ) : ZMod n) ^ m := by
                  rw [mul_comm (((q ^ 2 : ℕ) : ZMod n)) (j : ZMod n), mul_assoc,
                    ← pow_succ', Nat.sub_add_cancel hm_pos]
            _ = (j : ZMod n) := by rw [hq2m_one, mul_one]
        rwa [heq_s] at hmem_s
      exact hj_not_neg h_j_in_neg
    have h_neg_mem :
        ((q : ZMod n) * (j : ZMod n)) ∈ negDefiningSet n (bchDefiningSet n (q ^ 2) δ)ᶜ := by
      rw [mem_negDefiningSet_iff]
      simpa [neg_mul] using hqj_compl
    have hroot := (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcopF hα
      ((hTF.compl hcopF).negDefiningSet) ((q : ZMod n) * (j : ZMod n))).mpr h_neg_mem
    have hroot_vq : aeval (α ^ ((q : ZMod n) * (j : ZMod n)).val)
        (codewordToPoly (fun i ↦ v i ^ q)) = 0 := by
      rw [hp, map_mul, hroot, zero_mul]
    have hpow_eq : α ^ ((q : ZMod n) * (j : ZMod n)).val = (α ^ (0 + j)) ^ q := by
      rw [zero_add, ← pow_mul]
      have hpow_modE : ∀ k : ℕ, α ^ k = α ^ (k % n) := fun k ↦ by
        conv_lhs => rw [← Nat.mod_add_div k n]
        rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
      rw [hpow_modE ((q : ZMod n) * (j : ZMod n)).val, hpow_modE (j * q)]
      congr 1
      refine (ZMod.natCast_eq_natCast_iff' _ _ n).mp ?_
      rw [ZMod.natCast_zmod_val, Nat.cast_mul]
      ring
    rw [aeval_codewordToPoly, hpow_eq] at hroot_vq
    rw [aeval_codewordToPoly]
    have hv_sq : ∀ i : Fin n, (v i ^ q) ^ q = v i := fun i ↦ by
      rw [← pow_mul, ← sq, ← hcardF, FiniteField.pow_card]
    have hsum_sq :
        (∑ i : Fin n, algebraMap F E (v i) * (α ^ (0 + j)) ^ (i : ℕ)) ^ q =
          ∑ i : Fin n, algebraMap F E (v i ^ q) * ((α ^ (0 + j)) ^ q) ^ (i : ℕ) := by
      rw [hfro_sum Finset.univ (fun i : Fin n ↦ algebraMap F E (v i) * (α ^ (0 + j)) ^ (i : ℕ))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) q, pow_mul]
    have hroot_pow : (∑ i : Fin n, algebraMap F E (v i) * (α ^ (0 + j)) ^ (i : ℕ)) ^ q = 0 := by
      rw [hsum_sq]
      exact hroot_vq
    exact (pow_eq_zero_iff (FiniteField.ne_zero_of_natCard_eq_sq hq)).mp hroot_pow

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Counterexample to the $+1$ term in Theorem 3.3**
(`main.tex:131`):
at $q = 2$ ($F = \mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$), $m = 3$, $\mu = 1$, $n = 63$, and
$\delta = 7$, the Hermitian dual-containing BCH code ${\bf C} \subseteq \mathbb{F}_4^{63}$ with
defining set ${\bf T} = C_1 \cup \cdots \cup C_6$ contains the weight-$7$ codeword
$1 + X^9 + X^{18} + X^{27} + X^{36} + X^{45} + X^{54}$, so $d({\bf C}) \le 7 < 8 = \delta + 1$. -/
theorem theorem_3_3_counterexample_galoisField_two_two
    {E : Type*} [Field E] [Algebra (GaloisField 2 2) E] [Algebra.IsAlgebraic (GaloisField 2 2) E]
    {α : E} (hα : IsPrimitiveRoot α 63) :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    (cyclicCodeOfGenPoly 63
        (genPolyOfDefiningSet (GaloisField 2 2) α (bchDefiningSet 63 4 7)) :
      Set (Fin 63 → GaloisField 2 2)).hammingMinDist < 8 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hcardF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hcopF : (Fintype.card (GaloisField 2 2)).Coprime 63 := by rw [hcardF]; decide
  have hT : IsCyclotomicClosed 63 (Fintype.card (GaloisField 2 2)) (bchDefiningSet 63 4 7) := by
    rw [hcardF]
    exact isCyclotomicClosed_bchDefiningSet (by decide) 7
  let v : Fin 63 → GaloisField 2 2 := fun i ↦ if (i : ℕ) % 9 = 0 then 1 else 0
  have hv0 : v ≠ 0 := by
    intro h
    have h0 : v 0 = 0 := congrFun h 0
    simp [v] at h0
  have hwt : hammingNorm v = 7 := by
    have hfilt : (Finset.univ.filter fun i : Fin 63 ↦ v i ≠ 0) =
        Finset.univ.filter fun i : Fin 63 ↦ (i : ℕ) % 9 = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      split_ifs with hmod
      · exact ⟨fun _ ↦ hmod, fun _ ↦ one_ne_zero⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hmod⟩
    simp only [hammingNorm, hfilt]
    decide
  have hv_mem :
      v ∈ cyclicCodeOfGenPoly 63
        (genPolyOfDefiningSet (GaloisField 2 2) α (bchDefiningSet 63 4 7)) := by
    rw [mem_cyclicCodeOfGenPoly,
      ← Polynomial.map_dvd_map (algebraMap (GaloisField 2 2) E)
        (algebraMap (GaloisField 2 2) E).injective
        (genPolyOfDefiningSet_monic (GaloisField 2 2) α (bchDefiningSet 63 4 7)),
      map_genPolyOfDefiningSet_eq_prod (GaloisField 2 2) hcopF hα hT]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))) fun j hj ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, aeval_codewordToPoly]
    have hj_not_dvd : ¬ (7 ∣ j.val) := by
      rcases mem_bchDefiningSet_iff.mp hj with ⟨u, hu, hju⟩
      rw [Finset.mem_Ico] at hu
      rcases ZMod.mem_cyclotomicCoset.mp hju with ⟨k, rfl⟩
      intro hdvd
      have h7_63 : 7 ∣ 63 := by decide
      have hcast7 : ((((u : ZMod 63) * (4 : ZMod 63) ^ k).val : ℕ) : ZMod 7) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 7).mpr hdvd
      have hval_mod :
          ((((u : ZMod 63) * (4 : ZMod 63) ^ k).val : ℕ) : ZMod 7) =
            (u : ZMod 7) * (4 : ZMod 7) ^ k := by
        have hmod63 : (((u : ZMod 63) * (4 : ZMod 63) ^ k).val) % 7 = (u * 4 ^ k) % 7 := by
          rw [show (u : ZMod 63) * (4 : ZMod 63) ^ k = ((u * 4 ^ k : ℕ) : ZMod 63) by
            push_cast; rfl, ZMod.val_natCast]
          exact Nat.mod_mod_of_dvd _ h7_63
        rw [← ZMod.natCast_mod, hmod63, ZMod.natCast_mod]
        push_cast
        rfl
      rw [hval_mod] at hcast7
      have hu1 : 1 ≤ u := hu.1
      have hu7 : u < 7 := hu.2
      have hu_ne : (u : ZMod 7) ≠ 0 := by
        interval_cases u <;> decide
      have h4_ne : ((4 : ZMod 7) ^ k) ≠ 0 := pow_ne_zero k (by decide)
      exact mul_ne_zero hu_ne h4_ne hcast7
    have hsum_eq :
        (∑ i : Fin 63, algebraMap (GaloisField 2 2) E (v i) * (α ^ j.val) ^ (i : ℕ)) =
          ∑ k ∈ Finset.range 7, ((α ^ j.val) ^ 9) ^ k := by
      have hterm : ∀ i : Fin 63,
          algebraMap (GaloisField 2 2) E (v i) * (α ^ j.val) ^ (i : ℕ) =
            if (i : ℕ) % 9 = 0 then (α ^ j.val) ^ (i : ℕ) else 0 := fun i ↦ by
        simp only [v]
        split_ifs <;> simp
      have hsplit :
          (∑ i : Fin 63, algebraMap (GaloisField 2 2) E (v i) * (α ^ j.val) ^ (i : ℕ)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 63 ↦ (i : ℕ) % 9 = 0),
              (α ^ j.val) ^ (i : ℕ) := by
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [hsplit]
      refine Finset.sum_bij (fun i _ ↦ (i : ℕ) / 9) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_range]
        have := i.isLt
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        have hm₁ := (Finset.mem_filter.mp hi₁).2
        have hm₂ := (Finset.mem_filter.mp hi₂).2
        refine Fin.ext ?_
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨9 * k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Nat.mul_mod_right]⟩,
          Nat.mul_div_right k (by decide)⟩
      · intro i hi
        have hm := (Finset.mem_filter.mp hi).2
        have hdiv_eq : 9 * ((i : ℕ) / 9) = (i : ℕ) :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
        change (α ^ j.val) ^ (i : ℕ) = ((α ^ j.val) ^ 9) ^ ((i : ℕ) / 9)
        conv_lhs => rw [← hdiv_eq]
        rw [pow_mul]
    rw [hsum_eq]
    have hw7 : (((α ^ j.val) ^ 9) : E) ^ 7 = 1 := by
      rw [← pow_mul, ← pow_mul, show j.val * (9 * 7) = 63 * j.val by ring, pow_mul,
        hα.pow_eq_one, one_pow]
    have hw_ne1 : ((α ^ j.val) ^ 9 : E) ≠ 1 := by
      intro h1
      rw [← pow_mul, hα.pow_eq_one_iff_dvd] at h1
      have : 7 ∣ j.val := by omega
      exact hj_not_dvd this
    have hgeom := geom_sum_mul ((α ^ j.val) ^ 9) 7
    rw [hw7, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)
  have hle :
      (cyclicCodeOfGenPoly 63
          (genPolyOfDefiningSet (GaloisField 2 2) α (bchDefiningSet 63 4 7)) :
        Set (Fin 63 → GaloisField 2 2)).hammingMinDist ≤ hammingNorm v :=
    Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv_mem hv0
  omega

end Theorem32And33

end Papers.arxiv_2306_14342
