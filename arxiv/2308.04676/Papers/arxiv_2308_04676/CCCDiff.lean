module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.Preliminaries

/-!
# Extended Boolean Function Carriers and Difference Calculus for CCCs (`arXiv:2308.04676v1`)

This module defines the $q$-ary Complete Complementary Code (CCC) extended Boolean function
carriers from Section 4 of Hongyang Xiao and Xiwang Cao, *"New Constructions of Mutually
Orthogonal Complementary Sets and Z-Complementary Code Sets Based on Extended Boolean Functions"*
(`arXiv:2308.04676v1`), together with the minimal differing coordinate selector and single-digit
shift difference identities.

## Main declarations

* `Papers.arxiv_2308_04676.cccBaseEBF`, `Papers.arxiv_2308_04676.cccMemberEBFWithScale`,
  `Papers.arxiv_2308_04676.cccMemberEBF`, `Papers.arxiv_2308_04676.cccCodeSet`: partitioned
  quadratic plus higher-degree univariate extended Boolean functions $f(x)$, $f^p_n(x)$, and
  sequence-set family $\{\mathcal{F}^0, \dots, \mathcal{F}^{q^d-1}\}$.
* `Papers.arxiv_2308_04676.cccFirstDiff`,
  `Papers.arxiv_2308_04676.ccc_firstDiff_shift_invariant`: minimal lexicographic differing
  coordinate $(\alpha_1, \beta_1)$ ($\beta_1 \ge 1$) between distinct indices agreeing on all path
  starts $\pi_\alpha(0)$, and its invariance under modular shifts at $\pi_{\alpha_1}(\beta_1 - 1)$.
* `Papers.arxiv_2308_04676.ccc_case2_diff`: phase-exponent increment
  $t \cdot a_{\alpha_1, \beta_1 - 1} (i_{\pi_{\alpha_1}(\beta_1)} - j_{\pi_{\alpha_1}(\beta_1)})$
  under single-digit shifts at $\pi_{\alpha_1}(\beta_1 - 1)$.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 4):
  - Theorem 4.1 (`\label{8}`, lines 319–362): `cccBaseEBF`, `cccBaseEBF_def`, `cccBaseEBF_apply`,
    `cccMemberEBFWithScale`, `cccMemberEBFWithScale_def`, `cccMemberEBFWithScale_apply`,
    `cccMemberEBF`, `cccMemberEBF_def`, `cccMemberEBF_apply`, `cccCodeSet`, `cccCodeSet_def`,
    `cccCodeSet_apply`, `cccFirstDiff`, `ccc_firstDiff_shift_invariant`,
    `cccFirstDiff_fst_congr`, `ccc_case2_diff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section4CCCDiff

/-- Base extended Boolean function $f(x)$ combining $d$ quadratic paths on $\{0, \dots, m - 1\}$
with arbitrary univariate polynomials of degree $< q$:
$$f(x) = \sum_{\alpha=1}^d \sum_{\beta=1}^{m_\alpha - 1}
  a_{\alpha,\beta} x_{\pi_\alpha(\beta)} x_{\pi_\alpha(\beta+1)}
  + \sum_{l=1}^{q-1} \sum_{u=1}^m h_{u,l} x_u^l + h_0.$$ -/
def cccBaseEBF (q m d : ℕ) (len : Fin d → ℕ)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    ExtendedBooleanFun q m :=
  fun x ↦
    (∑ α : Fin d, ∑ β : Fin (len α - 1),
      a α β * x (π ⟨α, ⟨β.val, by omega⟩⟩) * x (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
    (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * x u ^ (l.val + 1)) +
    h₀

/-- Definitional unfolding equation for `cccBaseEBF`. -/
theorem cccBaseEBF_def (q m d : ℕ) (len : Fin d → ℕ)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    cccBaseEBF q m d len π a h h₀ = fun x ↦
      (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * x (π ⟨α, ⟨β.val, by omega⟩⟩) * x (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * x u ^ (l.val + 1)) +
      h₀ := rfl

/-- Pointwise evaluation equation for `cccBaseEBF`. -/
@[simp]
theorem cccBaseEBF_apply (q m d : ℕ) (len : Fin d → ℕ)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) (x : Fin m → ZMod q) :
    cccBaseEBF q m d len π a h h₀ x =
      (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * x (π ⟨α, ⟨β.val, by omega⟩⟩) * x (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * x u ^ (l.val + 1)) +
      h₀ := rfl

/-- Sequence-generator extended Boolean function with scalar multiplier $b$ on the terminal-vertex
linear terms $\sum_{\alpha=1}^d p_\alpha x_{\pi_\alpha(m_\alpha)}$, specializing to `cccMemberEBF`
at $b = 1$. -/
def cccMemberEBFWithScale (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p n : Fin (q ^ d)) :
    ExtendedBooleanFun q m :=
  fun x ↦
    cccBaseEBF q m d len π a h h₀ x +
    (∑ α : Fin d, qDigits q d n.val α * x (π ⟨α, ⟨0, hlen α⟩⟩)) +
    b * (∑ α : Fin d, qDigits q d p.val α *
      x (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩))

/-- Definitional unfolding equation for `cccMemberEBFWithScale`. -/
theorem cccMemberEBFWithScale_def (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p n : Fin (q ^ d)) :
    cccMemberEBFWithScale q m d len hlen π a h h₀ b p n = fun x ↦
      cccBaseEBF q m d len π a h h₀ x +
      (∑ α : Fin d, qDigits q d n.val α * x (π ⟨α, ⟨0, hlen α⟩⟩)) +
      b * (∑ α : Fin d, qDigits q d p.val α *
        x (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) := rfl

/-- Pointwise evaluation equation for `cccMemberEBFWithScale`. -/
@[simp]
theorem cccMemberEBFWithScale_apply (q m d : ℕ) (len : Fin d → ℕ)
    (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p n : Fin (q ^ d)) (x : Fin m → ZMod q) :
    cccMemberEBFWithScale q m d len hlen π a h h₀ b p n x =
      cccBaseEBF q m d len π a h h₀ x +
      (∑ α : Fin d, qDigits q d n.val α * x (π ⟨α, ⟨0, hlen α⟩⟩)) +
      b * (∑ α : Fin d, qDigits q d p.val α *
        x (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) := rfl

/-- Sequence-generator extended Boolean function $f^p_n(x)$ obtained from `cccBaseEBF` by adding
$q$-ary linear terms on path initial and terminal vertices:
$$f^p_n(x) = f(x) + \sum_{\alpha=1}^d n_\alpha x_{\pi_\alpha(1)}
  + \sum_{\alpha=1}^d p_\alpha x_{\pi_\alpha(m_\alpha)}.$$ -/
def cccMemberEBF (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q)
    (p n : Fin (q ^ d)) :
    ExtendedBooleanFun q m :=
  cccMemberEBFWithScale q m d len hlen π a h h₀ 1 p n

/-- Definitional unfolding equation for `cccMemberEBF`. -/
theorem cccMemberEBF_def (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q)
    (p n : Fin (q ^ d)) :
    cccMemberEBF q m d len hlen π a h h₀ p n =
      cccMemberEBFWithScale q m d len hlen π a h h₀ 1 p n := rfl

/-- Pointwise evaluation equation for `cccMemberEBF`. -/
@[simp]
theorem cccMemberEBF_apply (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q)
    (p n : Fin (q ^ d)) (x : Fin m → ZMod q) :
    cccMemberEBF q m d len hlen π a h h₀ p n x =
      cccMemberEBFWithScale q m d len hlen π a h h₀ 1 p n x := rfl

/-- Complete complementary code family $\{\mathcal{F}^0, \dots, \mathcal{F}^{q^d-1}\}$ of length
$q^m$ generated by `cccMemberEBF`. -/
def cccCodeSet (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    Fin (q ^ d) → Fin (q ^ d) → Fin (q ^ m) → ZMod q :=
  fun p n ↦
    ebfSeq q m (q ^ m)
      (cccMemberEBF q m d len hlen π a h h₀ p n)

/-- Definitional unfolding equation for `cccCodeSet`. -/
theorem cccCodeSet_def (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    cccCodeSet q m d len hlen π a h h₀ = fun p n ↦
      ebfSeq q m (q ^ m)
        (cccMemberEBF q m d len hlen π a h h₀ p n) := rfl

/-- Pointwise evaluation equation for `cccCodeSet`. -/
@[simp]
theorem cccCodeSet_apply (q m d : ℕ) (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q)
    (p n : Fin (q ^ d)) (i : Fin (q ^ m)) :
    cccCodeSet q m d len hlen π a h h₀ p n i =
      cccMemberEBF q m d len hlen π a h h₀ p n (qDigits q m i.val) :=
  ebfSeq_apply q m (q ^ m) _ i

/-- Lexicographically minimal partition coordinate $(\alpha_1, \beta_1)$ where the base-$q$ digits
of $i < j < q^m$ differ, given agreement on all initial coordinates $\pi_\alpha(0)$. -/
noncomputable def cccFirstDiff {q m d : ℕ} (hq : 2 ≤ q)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (i j : ℕ) (hij : i < j) (hi_m : i < q ^ m) (hj_m : j < q ^ m)
    (hagree_lo : ∀ α : Fin d,
      qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val) :
    Σ' p : (Σ α : Fin d, Fin (len α)),
      0 < p.2.val ∧
      (∀ α : Fin d, α < p.1 → ∀ β : Fin (len α),
        qDigit q i (π ⟨α, β⟩).val =
          qDigit q j (π ⟨α, β⟩).val) ∧
      (∀ β : Fin (len p.1), β < p.2 →
        qDigit q i (π ⟨p.1, β⟩).val =
          qDigit q j (π ⟨p.1, β⟩).val) ∧
      qDigit q i (π p).val ≠
        qDigit q j (π p).val := by
  classical
  have hex_α : ∃ α : Fin d, ∃ β : Fin (len α),
      qDigit q i (π ⟨α, β⟩).val ≠
        qDigit q j (π ⟨α, β⟩).val := by
    by_contra hall
    push Not at hall
    have hij_eq : i = j := by
      apply eq_of_qDigit_eq (q := q) (by omega)
      intro s
      by_cases hsm : s < m
      · obtain ⟨⟨α, β⟩, hπ⟩ := π.surjective ⟨s, hsm⟩
        have hs_eq : s = (π ⟨α, β⟩).val := (congrArg Fin.val hπ).symm
        rw [hs_eq]
        exact hall α β
      · have hpow : q ^ m ≤ q ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le hi_m hpow),
          qDigit_eq_zero_of_lt (lt_of_lt_of_le hj_m hpow)]
    omega
  let badα := (Finset.univ : Finset (Fin d)).filter (fun α ↦
    ∃ β : Fin (len α), qDigit q i (π ⟨α, β⟩).val ≠
      qDigit q j (π ⟨α, β⟩).val)
  have hbadα_ne : badα.Nonempty := by
    rcases hex_α with ⟨α, hα⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  let α₁ := badα.min' hbadα_ne
  have hα₁_mem := Finset.mem_filter.mp (Finset.min'_mem badα hbadα_ne)
  have hα₁_min : ∀ α : Fin d, α < α₁ → ∀ β : Fin (len α),
      qDigit q i (π ⟨α, β⟩).val =
        qDigit q j (π ⟨α, β⟩).val := by
    intro α hα β
    by_contra hne
    have hle := Finset.min'_le badα α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨β, hne⟩⟩)
    exact absurd (lt_of_lt_of_le hα hle) (lt_irrefl _)
  let badβ := (Finset.univ : Finset (Fin (len α₁))).filter (fun β ↦
    qDigit q i (π ⟨α₁, β⟩).val ≠
      qDigit q j (π ⟨α₁, β⟩).val)
  have hbadβ_ne : badβ.Nonempty := by
    rcases hα₁_mem.2 with ⟨β, hβ⟩
    exact ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  let β₁ := badβ.min' hbadβ_ne
  have hβ₁_ne : qDigit q i (π ⟨α₁, β₁⟩).val ≠
      qDigit q j (π ⟨α₁, β₁⟩).val :=
    (Finset.mem_filter.mp (Finset.min'_mem badβ hbadβ_ne)).2
  have hβ₁_pos : 0 < β₁.val := by
    by_contra h0
    have hβ0 : β₁ = ⟨0, hlen α₁⟩ := Fin.ext (by dsimp; omega)
    rw [hβ0] at hβ₁_ne
    exact hβ₁_ne (hagree_lo α₁)
  have hβ₁_min : ∀ β : Fin (len α₁), β < β₁ →
      qDigit q i (π ⟨α₁, β⟩).val =
        qDigit q j (π ⟨α₁, β⟩).val := by
    intro β hβ
    by_contra hne
    have hle := Finset.min'_le badβ β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact absurd (lt_of_lt_of_le hβ hle) (lt_irrefl _)
  exact ⟨⟨α₁, β₁⟩, hβ₁_pos, hα₁_min, hβ₁_min, hβ₁_ne⟩

/-- Shifting both $i$ and $j$ at the predecessor coordinate $\pi_{\alpha_1}(\beta_1 - 1)$
preserves the minimal differing coordinate pair `(cccFirstDiff ...).1`. -/
theorem ccc_firstDiff_shift_invariant {q m d : ℕ} (hq : 2 ≤ q)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (i j : ℕ) (hij : i < j) (hi_m : i < q ^ m) (hj_m : j < q ^ m)
    (hagree_lo : ∀ α : Fin d,
      qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val)
    (t : ZMod q) :
    let fd := cccFirstDiff hq len hlen π i j hij hi_m hj_m hagree_lo
    let s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
    let i' := qShiftDigit q m i s_star t
    let j' := qShiftDigit q m j s_star t
    have hij' : i' < j' := by
      have hagree_star : qDigit q i s_star.val =
          qDigit q j s_star.val :=
        fd.2.2.2.1 ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩
          (Fin.mk_lt_mk.mpr (Nat.sub_lt fd.2.1 Nat.one_pos))
      have hint := qShiftDigit_sub_eq_of_qDigit_eq
        hi_m hj_m s_star hagree_star t
      omega
    have hi'_m : i' < q ^ m := qShiftDigit_lt (by omega) s_star t
    have hj'_m : j' < q ^ m := qShiftDigit_lt (by omega) s_star t
    have hagree'_lo : ∀ α : Fin d,
        qDigit q i' (π ⟨α, ⟨0, hlen α⟩⟩).val =
          qDigit q j' (π ⟨α, ⟨0, hlen α⟩⟩).val := by
      intro α
      have hagree_star : qDigit q i s_star.val =
          qDigit q j s_star.val :=
        fd.2.2.2.1 ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩
          (Fin.mk_lt_mk.mpr (Nat.sub_lt fd.2.1 Nat.one_pos))
      by_cases hα : π ⟨α, ⟨0, hlen α⟩⟩ = s_star
      · rw [hα, qDigit_qShiftDigit_self (by omega),
          qDigit_qShiftDigit_self (by omega), hagree_star]
      · rw [qDigit_qShiftDigit_ne (by omega) hα,
          qDigit_qShiftDigit_ne (by omega) hα]
        exact hagree_lo α
    (cccFirstDiff hq len hlen π i' j' hij' hi'_m hj'_m hagree'_lo).1 = fd.1 := by
  intro fd s_star i' j' hij' hi'_m hj'_m hagree'_lo
  set fd' := cccFirstDiff hq len hlen π i' j' hij' hi'_m hj'_m hagree'_lo
  have hagree_star : qDigit q i s_star.val =
      qDigit q j s_star.val :=
    fd.2.2.2.1 ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩
      (Fin.mk_lt_mk.mpr (Nat.sub_lt fd.2.1 Nat.one_pos))
  have hpres : ∀ s : Fin m,
      (qDigit q i' s.val = qDigit q j' s.val) ↔
      (qDigit q i s.val = qDigit q j s.val) := by
    intro s
    by_cases hss : s = s_star
    · subst hss
      rw [qDigit_qShiftDigit_self (by omega),
        qDigit_qShiftDigit_self (by omega), hagree_star]
      simp
    · rw [qDigit_qShiftDigit_ne (by omega) hss,
        qDigit_qShiftDigit_ne (by omega) hss]
  have hα_eq : fd'.1.1 = fd.1.1 := by
    apply le_antisymm
    · by_contra hgt
      have hlt : fd.1.1 < fd'.1.1 := not_le.mp hgt
      have heq := fd'.2.2.1 fd.1.1 hlt fd.1.2
      rw [hpres (π fd.1)] at heq
      exact fd.2.2.2.2 heq
    · by_contra hgt
      have hlt : fd'.1.1 < fd.1.1 := not_le.mp hgt
      have heq := fd.2.2.1 fd'.1.1 hlt fd'.1.2
      rw [← hpres (π fd'.1)] at heq
      exact fd'.2.2.2.2 heq
  rcases hfd' : fd' with ⟨⟨α₁', β₁'⟩, _, _, hβ₁'_min, hβ₁'_ne⟩
  have hα_eq' : α₁' = fd.1.1 := by simpa [hfd'] using hα_eq
  subst hα_eq'
  change (⟨fd.1.1, β₁'⟩ : Σ α : Fin d, Fin (len α)) = ⟨fd.1.1, fd.1.2⟩
  congr 1
  apply le_antisymm
  · by_contra hgt
    have hlt : fd.1.2 < β₁' := not_le.mp hgt
    have heq := hβ₁'_min fd.1.2 hlt
    rw [hpres (π ⟨fd.1.1, fd.1.2⟩)] at heq
    exact fd.2.2.2.2 heq
  · by_contra hgt
    have hlt : β₁' < fd.1.2 := not_le.mp hgt
    have heq := fd.2.2.2.1 β₁' hlt
    rw [← hpres (π ⟨fd.1.1, β₁'⟩)] at heq
    exact hβ₁'_ne heq

/-- Proof-irrelevant congruence for the coordinate pair `(cccFirstDiff ...).1` across equal index
arguments `i₁ = i₂` and `j₁ = j₂`. -/
theorem cccFirstDiff_fst_congr {q m d : ℕ} (hq : 2 ≤ q)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    {i₁ j₁ i₂ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (hij₁ : i₁ < j₁) (hi₁ : i₁ < q ^ m) (hj₁ : j₁ < q ^ m)
    (hlo₁ : ∀ α : Fin d,
      qDigit q i₁ (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j₁ (π ⟨α, ⟨0, hlen α⟩⟩).val)
    (hij₂ : i₂ < j₂) (hi₂ : i₂ < q ^ m) (hj₂ : j₂ < q ^ m)
    (hlo₂ : ∀ α : Fin d,
      qDigit q i₂ (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j₂ (π ⟨α, ⟨0, hlen α⟩⟩).val) :
    (cccFirstDiff hq len hlen π i₁ j₁ hij₁ hi₁ hj₁ hlo₁).1 =
      (cccFirstDiff hq len hlen π i₂ j₂ hij₂ hi₂ hj₂ hlo₂).1 := by
  subst hi
  subst hj
  rfl

/-- Phase-exponent difference formula for `cccMemberEBFWithScale` under single-digit modular shifts
at the predecessor coordinate $\pi_{\alpha_1}(\beta_1 - 1)$. -/
theorem ccc_case2_diff {q m d : ℕ} (hq : 2 ≤ q)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p p' n : Fin (q ^ d)) (i j : ℕ)
    (α₁ : Fin d) (β₁ : Fin (len α₁)) (hβ₁_pos : 0 < β₁.val)
    (hβ₁_min : ∀ β : Fin (len α₁), β < β₁ →
      qDigit q i (π ⟨α₁, β⟩).val =
        qDigit q j (π ⟨α₁, β⟩).val)
    (t : ZMod q) :
    let s_star := π ⟨α₁, ⟨β₁.val - 1, by omega⟩⟩
    let i' := qShiftDigit q m i s_star t
    let j' := qShiftDigit q m j s_star t
    (cccMemberEBFWithScale q m d len hlen π a h h₀ b p n
      (qDigits q m i') -
     cccMemberEBFWithScale q m d len hlen π a h h₀ b p' n
      (qDigits q m j')) =
    (cccMemberEBFWithScale q m d len hlen π a h h₀ b p n
      (qDigits q m i) -
     cccMemberEBFWithScale q m d len hlen π a h h₀ b p' n
      (qDigits q m j)) +
      t * (a α₁ ⟨β₁.val - 1, by omega⟩ *
        (qDigit q i (π ⟨α₁, β₁⟩).val -
         qDigit q j (π ⟨α₁, β₁⟩).val)) := by
  intro s_star i' j'
  let xi : Fin m → ZMod q := qDigits q m i
  let xj : Fin m → ZMod q := qDigits q m j
  let xi' : Fin m → ZMod q := qDigits q m i'
  let xj' : Fin m → ZMod q := qDigits q m j'
  have hxi'_self : xi' s_star = xi s_star + t := by
    simp only [xi', xi, qDigits_def]
    exact qDigit_qShiftDigit_self (by omega) s_star t
  have hxj'_self : xj' s_star = xj s_star + t := by
    simp only [xj', xj, qDigits_def]
    exact qDigit_qShiftDigit_self (by omega) s_star t
  have hxi'_ne : ∀ s : Fin m, s ≠ s_star → xi' s = xi s := by
    intro s hs
    simp only [xi', xi, qDigits_def]
    exact qDigit_qShiftDigit_ne (by omega) hs t
  have hxj'_ne : ∀ s : Fin m, s ≠ s_star → xj' s = xj s := by
    intro s hs
    simp only [xj', xj, qDigits_def]
    exact qDigit_qShiftDigit_ne (by omega) hs t
  have hxi_eq : ∀ s : Fin m, xi s = qDigit q i s.val := fun _ ↦
    qDigits_apply q m i _
  have hxj_eq : ∀ s : Fin m, xj s = qDigit q j s.val := fun _ ↦
    qDigits_apply q m j _
  have hagree_star : xi s_star = xj s_star := by
    rw [hxi_eq, hxj_eq]
    exact hβ₁_min ⟨β₁.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hagree'_star : xi' s_star = xj' s_star := by
    rw [hxi'_self, hxj'_self, hagree_star]
  have hpoly_eq : (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * xi' u ^ (l.val + 1)) -
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * xj' u ^ (l.val + 1)) =
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * xi u ^ (l.val + 1)) -
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * xj u ^ (l.val + 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hus : u = s_star
    · subst hus
      rw [hagree_star, hagree'_star, sub_self, sub_self]
    · rw [hxi'_ne u hus, hxj'_ne u hus]
  have hn_eq :
      (∑ α : Fin d, qDigits q d n.val α * xi' (π ⟨α, ⟨0, hlen α⟩⟩)) -
      (∑ α : Fin d, qDigits q d n.val α * xj' (π ⟨α, ⟨0, hlen α⟩⟩)) =
      (∑ α : Fin d, qDigits q d n.val α * xi (π ⟨α, ⟨0, hlen α⟩⟩)) -
      (∑ α : Fin d, qDigits q d n.val α * xj (π ⟨α, ⟨0, hlen α⟩⟩)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : π ⟨α, ⟨0, hlen α⟩⟩ = s_star
    · rw [hα, hagree_star, hagree'_star, sub_self, sub_self]
    · rw [hxi'_ne _ hα, hxj'_ne _ hα]
  have hp_eq :
      (∑ α : Fin d, qDigits q d p.val α *
        xi' (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) -
      (∑ α : Fin d, qDigits q d p'.val α *
        xj' (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) =
      (∑ α : Fin d, qDigits q d p.val α *
        xi (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) -
      (∑ α : Fin d, qDigits q d p'.val α *
        xj (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hne : π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩ ≠ s_star := by
      intro heq
      have hinj := π.injective heq
      have hfst : α = α₁ := (Sigma.ext_iff.mp hinj).1
      rcases hfst with rfl
      have hsnd := Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp hinj).2)
      have hβ₁_lt : β₁.val < len α := β₁.isLt
      omega
    rw [hxi'_ne _ hne, hxj'_ne _ hne]
  have hquad_eq :
      ((∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * xi' (π ⟨α, ⟨β.val, by omega⟩⟩) * xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
       (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * xj' (π ⟨α, ⟨β.val, by omega⟩⟩) * xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) =
      ((∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * xi (π ⟨α, ⟨β.val, by omega⟩⟩) * xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
       (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * xj (π ⟨α, ⟨β.val, by omega⟩⟩) * xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
      t * (a α₁ ⟨β₁.val - 1, by omega⟩ *
        (xi (π ⟨α₁, β₁⟩) - xj (π ⟨α₁, β₁⟩))) := by
    have hβ₁_lt : β₁.val < len α₁ := β₁.isLt
    have hβ₁_pos' : 0 < β₁.val := hβ₁_pos
    let β₀ : Fin (len α₁ - 1) := ⟨β₁.val - 1, by omega⟩
    have hβ₀_succ : (⟨β₀.val + 1, by omega⟩ : Fin (len α₁)) = β₁ := by
      ext
      dsimp [β₀]
      omega
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit_α : ∀ α : Fin d,
        ((∑ β : Fin (len α - 1),
          a α β * xi' (π ⟨α, ⟨β.val, by omega⟩⟩) * xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
         (∑ β : Fin (len α - 1),
          a α β * xj' (π ⟨α, ⟨β.val, by omega⟩⟩) * xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) =
        ((∑ β : Fin (len α - 1),
          a α β * xi (π ⟨α, ⟨β.val, by omega⟩⟩) * xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
         (∑ β : Fin (len α - 1),
          a α β * xj (π ⟨α, ⟨β.val, by omega⟩⟩) * xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
        (if α = α₁ then
          t * (a α₁ β₀ * (xi (π ⟨α₁, β₁⟩) - xj (π ⟨α₁, β₁⟩)))
        else 0) := by
      intro α
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      by_cases hα : α = α₁
      · rcases hα with rfl
        rw [ite_eq_left rfl]
        have hsplit_β : ∀ β : Fin (len α - 1),
            (a α β * xi' (π ⟨α, ⟨β.val, by omega⟩⟩) * xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩) -
             a α β * xj' (π ⟨α, ⟨β.val, by omega⟩⟩) * xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) =
            (a α β * xi (π ⟨α, ⟨β.val, by omega⟩⟩) * xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩) -
             a α β * xj (π ⟨α, ⟨β.val, by omega⟩⟩) * xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
            (if β = β₀ then
              t * (a α β₀ * (xi (π ⟨α, β₁⟩) - xj (π ⟨α, β₁⟩)))
            else 0) := by
          intro β
          by_cases hβ : β = β₀
          · rcases hβ with rfl
            have hp1 : π ⟨α, ⟨β₀.val, by omega⟩⟩ = s_star := rfl
            have hp2 : π ⟨α, ⟨β₀.val + 1, by omega⟩⟩ = π ⟨α, β₁⟩ := by
              rw [hβ₀_succ]
            have hne_succ : π ⟨α, β₁⟩ ≠ s_star := by
              intro heq
              have hinj := π.injective heq
              have hsnd := Sigma.ext_iff.mp hinj
              have hv := Fin.mk.inj (eq_of_heq hsnd.2)
              omega
            rw [hp1, hp2, hxi'_self, hxj'_self, hxi'_ne _ hne_succ, hxj'_ne _ hne_succ,
              hagree_star, ite_eq_left rfl]
            ring
          · rw [ite_eq_right hβ, add_zero]
            have hne1 : π ⟨α, ⟨β.val, by omega⟩⟩ ≠ s_star := by
              intro heq
              have hsnd := (Sigma.ext_iff.mp (π.injective heq)).2
              have hv := Fin.mk.inj (eq_of_heq hsnd)
              exact hβ (Fin.ext hv)
            rw [hxi'_ne _ hne1, hxj'_ne _ hne1]
            by_cases hne2 : π ⟨α, ⟨β.val + 1, by omega⟩⟩ = s_star
            · have hsnd := (Sigma.ext_iff.mp (π.injective hne2)).2
              have hv := Fin.mk.inj (eq_of_heq hsnd)
              have hβ_lt : (⟨β.val, by omega⟩ : Fin (len α)) < β₁ :=
                Fin.mk_lt_mk.mpr (by omega)
              have h1 : xi (π ⟨α, ⟨β.val, by omega⟩⟩) =
                  xj (π ⟨α, ⟨β.val, by omega⟩⟩) := by
                rw [hxi_eq, hxj_eq]
                exact hβ₁_min ⟨β.val, by omega⟩ hβ_lt
              rw [hne2, h1, hagree_star, hagree'_star, sub_self, sub_self]
            · rw [hxi'_ne _ hne2, hxj'_ne _ hne2]
        simp_rw [hsplit_β, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      · rw [ite_eq_right hα, add_zero]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hne1 : π ⟨α, ⟨β.val, by omega⟩⟩ ≠ s_star := by
          intro heq
          exact hα (Sigma.ext_iff.mp (π.injective heq)).1
        have hne2 : π ⟨α, ⟨β.val + 1, by omega⟩⟩ ≠ s_star := by
          intro heq
          exact hα (Sigma.ext_iff.mp (π.injective heq)).1
        rw [hxi'_ne _ hne1, hxj'_ne _ hne1, hxi'_ne _ hne2, hxj'_ne _ hne2]
    simp_rw [hsplit_α, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', β₀]
  rw [← hxi_eq (π ⟨α₁, β₁⟩), ← hxj_eq (π ⟨α₁, β₁⟩)]
  simp only [cccMemberEBFWithScale, cccBaseEBF]
  calc
    _ = ((∑ α : Fin d, ∑ β : Fin (len α - 1),
          a α β * xi' (π ⟨α, ⟨β.val, by omega⟩⟩) * xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
         (∑ α : Fin d, ∑ β : Fin (len α - 1),
          a α β * xj' (π ⟨α, ⟨β.val, by omega⟩⟩) * xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
        ((∑ u : Fin m, ∑ l : Fin (q - 1), h u l * xi' u ^ (l.val + 1)) -
         (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * xj' u ^ (l.val + 1))) +
        ((∑ α : Fin d, qDigits q d n.val α * xi' (π ⟨α, ⟨0, hlen α⟩⟩)) -
         (∑ α : Fin d, qDigits q d n.val α * xj' (π ⟨α, ⟨0, hlen α⟩⟩))) +
        b * ((∑ α : Fin d, qDigits q d p.val α *
          xi' (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) -
         (∑ α : Fin d, qDigits q d p'.val α *
          xj' (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩))) := by ring
    _ = _ := by
      rw [hquad_eq, hpoly_eq, hn_eq, hp_eq]
      change _ = _ + t * (a α₁ ⟨β₁.val - 1, by omega⟩ *
        (xi (π ⟨α₁, β₁⟩) - xj (π ⟨α₁, β₁⟩)))
      ring

end Section4CCCDiff

end Papers.arxiv_2308_04676
