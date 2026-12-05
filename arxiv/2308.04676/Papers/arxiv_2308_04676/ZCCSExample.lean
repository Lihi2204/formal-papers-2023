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

public import Papers.arxiv_2308_04676.ZCCS

/-!
# Quaternary $(16, 4, 64, 16)$-ZCCS Example and Figures 1–2 (`arXiv:2308.04676v1`, Example 4.4)

This module formalizes the quaternary $(16, 4, 64, 16)$-ZCCS example and correlation spectra from
Section 4 of Hongyang Xiao and Xiwang Cao, *"New Constructions of Mutually Orthogonal
Complementary Sets and Z-Complementary Code Sets Based on Extended Boolean Functions"*
(`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.example44Family`, `Papers.arxiv_2308_04676.example44Fig1Family`,
  `Papers.arxiv_2308_04676.example_4_4_isOptimalZCCS`: optimality of the quaternary
  $(16, 4, 64, 16)$-ZCCS families for both the literal coefficients
  $(h_{3,1}, h_{3,2}, h_{3,3}) = (2, 0, 3)$ and the companion coefficients $(2, 1, 1)$.
* `Papers.arxiv_2308_04676.example_4_4_crossCorr_F3_F10`,
  `Papers.arxiv_2308_04676.example_4_4_fig1_crossCorr_F3_F10`: identical vanishing of the
  sequence-set cross-correlation between $\mathcal{F}^3$ and $\mathcal{F}^{10}$ across all shifts
  $|\tau| < 64$ for both `example44Family` and `example44Fig1Family`.
* `Papers.arxiv_2308_04676.example_4_4_fig1_autoCorr`: exact autocorrelation spectrum of
  `example44Fig1Family 3` ($256$ at $\tau = 0$, $64$ at $\tau = \pm 16$, $-64$ at $\tau = \pm 48$,
  and $0$ elsewhere).
* `Papers.arxiv_2308_04676.printedF3`, `Papers.arxiv_2308_04676.printedF10`,
  `Papers.arxiv_2308_04676.example_4_4_literal_discrepancy`,
  `Papers.arxiv_2308_04676.example_4_4_printed_matrix_mismatch`: verbatim $4 \times 64$ matrices
  displayed in Example 4.4 of `cc.tex`, out-of-zone autocorrelation values
  $R_{\mathcal{F}^3}(16) = R_{\mathcal{F}^3}(48) = 64 i$ for `example44Family`, structural
  block-offset and $x_2 = 2$ shift characterization, and exact entry-mismatch counts ($160 / 256$
  for `example44Family`, $96 / 256$ for `example44Fig1Family`).

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 4):
  - Example 4.4 (`\label{7}`, lines 411–441): `example44Family`, `example44Fig1Family`,
    `printedF3`, `printedF10`, `example_4_4_isOptimalZCCS`, `example_4_4_literal_discrepancy`,
    `example_4_4_printed_matrix_mismatch`.
  - Figure 1 (`Figure1.png`, lines 443–449): `example_4_4_fig1_autoCorr`.
  - Figure 2 (`Figure2.png`, lines 450–456): `example_4_4_crossCorr_F3_F10`,
    `example_4_4_fig1_crossCorr_F3_F10`.

## Formalization Notes

* With the literal printed coefficients $(h_{3,1}, h_{3,2}, h_{3,3}) = (2, 0, 3)$ in Example 4.4,
  the out-of-zone autocorrelations satisfy $R_{\mathcal{F}^3}(16) = R_{\mathcal{F}^3}(48) = 64 i$,
  while `Figure1.png` plots the real autocorrelation spectrum $256, +64, 0, -64$ achieved by
  $(h_{3,1}, h_{3,2}, h_{3,3}) = (2, 1, 1)$ (`example_4_4_fig1_autoCorr`). Moreover, both displayed
  $4 \times 64$ matrices for $\mathcal{F}^3$ and $\mathcal{F}^{10}$ in `cc.tex` (`printedF3`,
  `printedF10`) use block offsets $(0, 0, 0, 0)$ and $(0, 2, 0, 2)$ ($h_3 \equiv 0 \pmod 4$) and
  shift all $64$ entries with $x_2 = 2$ by $+2 \pmod 4$, so `example44Family` differs in $160 / 256$
  entries and `example44Fig1Family` differs in $96 / 256$ entries
  (`example_4_4_literal_discrepancy`, `example_4_4_printed_matrix_mismatch`). Both parameter
  choices yield optimal quaternary $(16, 4, 64, 16)$-ZCCSs (`example_4_4_isOptimalZCCS`) with zero
  cross-correlation between $\mathcal{F}^3$ and $\mathcal{F}^{10}$ across $|\tau| < 64$
  (`example_4_4_crossCorr_F3_F10`, `example_4_4_fig1_crossCorr_F3_F10`). See
  `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section4Example

private def example44Equiv : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 where
  toFun p := ⟨1 - p.2.val, by omega⟩
  invFun s := ⟨0, ⟨1 - s.val, by omega⟩⟩
  left_inv := by rintro ⟨α, β⟩; fin_cases α; fin_cases β <;> decide
  right_inv s := by fin_cases s <;> decide

private def example44Univar (h3 : Fin 3 → ZMod 4) : Fin 3 → Fin 3 → ZMod 4
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, l => h3 l

/-- Quaternary $(16, 4, 64, 16)$-ZCCS family $\{\mathcal{F}^0, \dots, \mathcal{F}^{15}\}$ generated
by `zccsCodeSet` at $q = 4$, $m = 3$, $v = 1$, $d = 1$, $m_1 = 2$,
$(\pi_1(1), \pi_1(2)) = (2, 1)$, $a_{1,1} = b = 1$, $h_0 = 1$,
$(h_{1,1}, h_{2,1}, h_{3,1}) = (1, 2, 2)$, $(h_{1,2}, h_{2,2}, h_{3,2}) = (3, 1, 0)$, and
$(h_{1,3}, h_{2,3}, h_{3,3}) = (2, 1, 3)$. -/
def example44Family : Fin 16 → Fin 4 → Fin 64 → ZMod 4 :=
  fun p n i ↦
    zccsCodeSet 4 3 1 1 (by decide) (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv
      (fun _ _ ↦ 1) (example44Univar ![2, 0, 3]) 1 1
      ⟨p.val, Nat.lt_of_lt_of_eq p.isLt (by decide)⟩
      ⟨n.val, Nat.lt_of_lt_of_eq n.isLt (by decide)⟩
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by decide)⟩

/-- Companion quaternary $(16, 4, 64, 16)$-ZCCS family generated by `zccsCodeSet` with top-variable
univariate coefficients $(h_{3,1}, h_{3,2}, h_{3,3}) = (2, 1, 1)$. -/
def example44Fig1Family : Fin 16 → Fin 4 → Fin 64 → ZMod 4 :=
  fun p n i ↦
    zccsCodeSet 4 3 1 1 (by decide) (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv
      (fun _ _ ↦ 1) (example44Univar ![2, 1, 1]) 1 1
      ⟨p.val, Nat.lt_of_lt_of_eq p.isLt (by decide)⟩
      ⟨n.val, Nat.lt_of_lt_of_eq n.isLt (by decide)⟩
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by decide)⟩

/-- Both `example44Family` and `example44Fig1Family` are optimal quaternary
$(16, 4, 64, 16)$-ZCCSs. -/
theorem example_4_4_isOptimalZCCS :
    IsOptimalZCCS 4 16 4 64 16 example44Family ∧
    IsOptimalZCCS 4 16 4 64 16 example44Fig1Family := by
  have h1 := remark_4_3_optimal_zccs (q := 4) (m := 3) (d := 1) (v := 1)
    (by decide) (by decide)
    (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv (fun _ _ ↦ 1) (fun _ _ ↦ isUnit_one)
    (example44Univar ![2, 0, 3]) 1 1 isUnit_one
  have h2 := remark_4_3_optimal_zccs (q := 4) (m := 3) (d := 1) (v := 1)
    (by decide) (by decide)
    (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv (fun _ _ ↦ 1) (fun _ _ ↦ isUnit_one)
    (example44Univar ![2, 1, 1]) 1 1 isUnit_one
  have heq1 : zccsCodeSet 4 3 1 1 (by decide) (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv
      (fun _ _ ↦ 1) (example44Univar ![2, 0, 3]) 1 1 = example44Family := by
    ext p n i; simp only [example44Family, Fin.eta]
  have heq2 : zccsCodeSet 4 3 1 1 (by decide) (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv
      (fun _ _ ↦ 1) (example44Univar ![2, 1, 1]) 1 1 = example44Fig1Family := by
    ext p n i; simp only [example44Fig1Family, Fin.eta]
  rw [heq1] at h1
  rw [heq2] at h2
  exact ⟨h1, h2⟩

private def example44LowUnivar : Fin 2 → Fin 3 → ZMod 4
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1

private def example44LowCCC : Fin 4 → Fin 4 → Fin 16 → ZMod 4 :=
  fun p₀ n ↦ ebfSeq 4 2 (4 ^ 2)
    (cccMemberEBFWithScale 4 2 1 (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv
      (fun _ _ ↦ 1) example44LowUnivar 1 1 p₀ n)

private lemma isCCC_example44LowCCC : IsCCC 4 4 16 example44LowCCC :=
  ccc_aux (q := 4) (m := 2) (d := 1) (by decide)
    (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv (fun _ _ ↦ 1) (fun _ _ ↦ isUnit_one)
    example44LowUnivar 1 1 isUnit_one

private lemma example44LowCCC_crossCorr_eq_zero {p₀ p₀' : Fin 4} (hne : p₀ ≠ p₀') (τ : ℤ) :
    setCrossCorr 4 4 16 (example44LowCCC p₀) (example44LowCCC p₀') τ = 0 := by
  have hmocs := isMOCS_iff.mp
    (isCCC_iff.mp isCCC_example44LowCCC)
  by_cases hτ : |τ| ≤ (16 : ℕ) - 1
  · exact hmocs.2 p₀ p₀' hne τ hτ
  · rw [setCrossCorr_def]
    exact Finset.sum_eq_zero fun _ _ ↦
      aperiodicCrossCorr_eq_zero_of_abs_ge _ _ (by omega)

private lemma example44LowCCC_autoCorr_of_ne_zero (p₀ : Fin 4) {τ : ℤ} (hτ0 : τ ≠ 0) :
    setCrossCorr 4 4 16 (example44LowCCC p₀) (example44LowCCC p₀) τ = 0 := by
  have hmocs := isMOCS_iff.mp
    (isCCC_iff.mp isCCC_example44LowCCC)
  by_cases hτ : |τ| ≤ (16 : ℕ) - 1
  · rw [← setAutoCorr_def]
    exact (isGolayComplementarySet_iff.mp (hmocs.1 p₀)) τ hτ0 hτ
  · rw [setCrossCorr_def]
    exact Finset.sum_eq_zero fun _ _ ↦
      aperiodicCrossCorr_eq_zero_of_abs_ge _ _ (by omega)

private lemma example44LowCCC_autoCorr_zero (p₀ : Fin 4) :
    setCrossCorr 4 4 16 (example44LowCCC p₀) (example44LowCCC p₀) 0 = 64 := by
  rw [← setAutoCorr_def, setAutoCorr_zero]
  norm_num

private def example44High (h3 : Fin 3 → ZMod 4) (p₁ : ZMod 4) (e : Fin 4) : ZMod 4 :=
  let x₂ : ZMod 4 := (e.val : ZMod 4)
  h3 0 * x₂ + h3 1 * x₂ ^ 2 + h3 2 * x₂ ^ 3 + p₁ * x₂

private lemma example44_general_block (h3 : Fin 3 → ZMod 4) (p : Fin 16) (n : Fin 4)
    (e : Fin 4) (r : Fin 16) :
    zccsCodeSet 4 3 1 1 (by decide) (fun _ ↦ 2) (fun _ ↦ by decide) example44Equiv
      (fun _ _ ↦ 1) (example44Univar h3) 1 1
      ⟨p.val, Nat.lt_of_lt_of_eq p.isLt (by decide)⟩
      ⟨n.val, Nat.lt_of_lt_of_eq n.isLt (by decide)⟩
      ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ =
    example44LowCCC ⟨p.val % 4, by omega⟩ n r +
      example44High h3 (((p.val / 4) % 4 : ℕ) : ZMod 4) e := by
  dsimp only [example44LowCCC, example44High]
  rw [zccsCodeSet_apply, ebfSeq_apply, zccsMemberEBF_apply, zccsBaseEBF_apply,
    cccMemberEBFWithScale_apply, cccBaseEBF_apply]
  have hlo_dig : ∀ s : Fin 2,
      qDigits 4 3 (e.val * 16 + r.val) ⟨s.val, by omega⟩ =
        qDigits 4 2 r.val s := by
    intro s
    rw [qDigits_def, qDigits_def]
    dsimp only
    have hidx : e.val * 16 + r.val = r.val + e.val * 4 ^ 2 := by ring
    rw [hidx]
    exact qDigit_add_mul_pow s.isLt
  have hd2 : qDigits 4 3 (e.val * 16 + r.val) 2 = (e.val : ZMod 4) := by
    rw [qDigits_def]
    dsimp only
    rw [qDigit_def]
    have hdiv : (e.val * 16 + r.val) / 4 ^ (2 : Fin 3).val = e.val := by
      have := r.isLt
      change (e.val * 16 + r.val) / 16 = e.val
      omega
    rw [hdiv]
  have hp_lo : ∀ α : Fin 1,
      qDigits 4 (1 + 1) p.val ⟨α.val, by omega⟩ =
        qDigits 4 1 (p.val % 4) α := by
    intro α; fin_cases α
    rw [qDigits_def, qDigits_def]
    dsimp only
    rw [qDigit_def, qDigit_def]
    simp [← ZMod.natCast_mod]
  have hp_hi : qDigits 4 (1 + 1) p.val ⟨1 + (0 : Fin 1).val, by omega⟩ =
      (((p.val / 4) % 4 : ℕ) : ZMod 4) := by
    rw [qDigits_def]; dsimp only
    rw [qDigit_def, ← ZMod.natCast_mod]; simp
  have hquad_eq :
      (∑ α : Fin 1, ∑ β : Fin 1,
        (1 : ZMod 4) *
          qDigits 4 3 (e.val * 16 + r.val)
            ⟨(example44Equiv ⟨α, ⟨β.val, by omega⟩⟩).val, by omega⟩ *
          qDigits 4 3 (e.val * 16 + r.val)
            ⟨(example44Equiv ⟨α, ⟨β.val + 1, by omega⟩⟩).val, by omega⟩) =
      (∑ α : Fin 1, ∑ β : Fin 1,
        (1 : ZMod 4) *
          qDigits 4 2 r.val (example44Equiv ⟨α, ⟨β.val, by omega⟩⟩) *
          qDigits 4 2 r.val (example44Equiv ⟨α, ⟨β.val + 1, by omega⟩⟩)) := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [hlo_dig, hlo_dig]
  have hpoly_eq :
      (∑ u : Fin 3, ∑ l : Fin 3,
        example44Univar h3 u l *
          qDigits 4 3 (e.val * 16 + r.val) u ^ (l.val + 1)) =
      (∑ u : Fin 2, ∑ l : Fin 3,
        example44LowUnivar u l * qDigits 4 2 r.val u ^ (l.val + 1)) +
      (h3 0 * (e.val : ZMod 4) + h3 1 * (e.val : ZMod 4) ^ 2 +
        h3 2 * (e.val : ZMod 4) ^ 3) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    have hd0 : qDigits 4 3 (e.val * 16 + r.val) 0 =
        qDigits 4 2 r.val 0 := hlo_dig 0
    have hd1 : qDigits 4 3 (e.val * 16 + r.val) 1 =
        qDigits 4 2 r.val 1 := hlo_dig 1
    have hu0 : ∀ l : Fin 3,
        example44Univar h3 0 l *
            qDigits 4 3 (e.val * 16 + r.val) 0 ^ (l.val + 1) =
          example44LowUnivar 0 l * qDigits 4 2 r.val 0 ^ (l.val + 1) := by
      intro l; rw [hd0]; fin_cases l <;> rfl
    have hu1 : ∀ l : Fin 3,
        example44Univar h3 1 l *
            qDigits 4 3 (e.val * 16 + r.val) 1 ^ (l.val + 1) =
          example44LowUnivar 1 l * qDigits 4 2 r.val 1 ^ (l.val + 1) := by
      intro l; rw [hd1]; fin_cases l <;> rfl
    simp_rw [hu0, hu1]
    congr 1
    rw [Fin.sum_univ_three, hd2]
    change h3 0 * (e.val : ZMod 4) ^ 1 + h3 1 * (e.val : ZMod 4) ^ 2 +
      h3 2 * (e.val : ZMod 4) ^ 3 = _
    ring
  have hn_eq :
      (∑ α : Fin 1, qDigits 4 1 n.val α *
        qDigits 4 3 (e.val * 16 + r.val)
          ⟨(example44Equiv ⟨α, ⟨0, by decide⟩⟩).val, by omega⟩) =
      (∑ α : Fin 1, qDigits 4 1 n.val α *
        qDigits 4 2 r.val (example44Equiv ⟨α, ⟨0, by decide⟩⟩)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [hlo_dig]
  have hp_lo_eq :
      (∑ α : Fin 1, qDigits 4 (1 + 1) p.val ⟨α.val, by omega⟩ *
        qDigits 4 3 (e.val * 16 + r.val)
          ⟨(example44Equiv ⟨α, ⟨2 - 1, by decide⟩⟩).val, by omega⟩) =
      (∑ α : Fin 1, qDigits 4 1 (p.val % 4) α *
        qDigits 4 2 r.val (example44Equiv ⟨α, ⟨2 - 1, by decide⟩⟩)) :=
    Finset.sum_congr rfl fun α _ ↦ by rw [hlo_dig, hp_lo α]
  have hp_hi_eq :
      (∑ k : Fin 1, qDigits 4 (1 + 1) p.val ⟨1 + k.val, by omega⟩ *
        qDigits 4 3 (e.val * 16 + r.val) ⟨3 - 1 + k.val, by omega⟩) =
      (((p.val / 4) % 4 : ℕ) : ZMod 4) * (e.val : ZMod 4) := by
    rw [Fin.sum_univ_one, hp_hi]
    have hidx2 : (⟨3 - 1 + (0 : Fin 1).val, by omega⟩ : Fin 3) = 2 := rfl
    rw [hidx2, hd2]
  dsimp only
  rw [hquad_eq, hpoly_eq, hn_eq, hp_lo_eq, hp_hi_eq]
  ring

private lemma phaseChar_four_two : phaseChar 4 2 = -1 := by
  rw [phaseChar_def]
  have hv : (2 : ZMod 4).val = 2 := by decide
  have h : (2 * Real.pi * Complex.I * ((2 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℂ)) =
      Real.pi * Complex.I := by rw [hv]; push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma phaseChar_four_three : phaseChar 4 3 = -Complex.I := by
  have h3 : (3 : ZMod 4) = -(1 : ZMod 4) := by decide
  rw [h3, ← star_phaseChar, phaseChar_four_one]
  simp

private noncomputable def highNonnegSum (u₁ u₂ : Fin 4 → ZMod 4) (k : ℕ) : ℂ :=
  ∑ e : Fin 4, if h : e.val + k < 4 then
    phaseChar 4 (u₁ e - u₂ ⟨e.val + k, h⟩)
  else 0

private noncomputable def highWrapSum (u₁ u₂ : Fin 4 → ZMod 4) (k : ℕ) : ℂ :=
  ∑ e : Fin 4, if h : e.val + k + 1 < 4 then
    phaseChar 4 (u₁ e - u₂ ⟨e.val + k + 1, h⟩)
  else 0

private lemma highNonnegSum_one (u : Fin 4 → ZMod 4) :
    highNonnegSum u u 1 =
      phaseChar 4 (u 0 - u 1) +
      phaseChar 4 (u 1 - u 2) +
      phaseChar 4 (u 2 - u 3) := by
  dsimp only [highNonnegSum]
  rw [Fin.sum_univ_four, dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), dite_eq_right (by decide), add_zero]
  rfl

private lemma highNonnegSum_two (u : Fin 4 → ZMod 4) :
    highNonnegSum u u 2 =
      phaseChar 4 (u 0 - u 2) +
      phaseChar 4 (u 1 - u 3) := by
  dsimp only [highNonnegSum]
  rw [Fin.sum_univ_four, dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_right (by decide), dite_eq_right (by decide), add_zero, add_zero]
  rfl

private lemma highNonnegSum_three (u : Fin 4 → ZMod 4) :
    highNonnegSum u u 3 = phaseChar 4 (u 0 - u 3) := by
  dsimp only [highNonnegSum]
  rw [Fin.sum_univ_four, dite_eq_left (by decide), dite_eq_right (by decide),
    dite_eq_right (by decide), dite_eq_right (by decide), add_zero, add_zero, add_zero]
  rfl

private def block64Equiv : Fin 4 × Fin 16 ≃ Fin 64 where
  toFun p := ⟨p.1.val * 16 + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun x := (⟨x.val / 16, by omega⟩, ⟨x.val % 16, by omega⟩)
  left_inv p := by ext <;> (dsimp; have := p.2.isLt; omega)
  right_inv x := by ext; dsimp; omega

private lemma low16_nonneg_sum (G₁ G₂ : Fin 4 → Fin 16 → ZMod 4) (s : ℕ) :
    (∑ n : Fin 4, ∑ r : Fin 16,
      if hr : r.val + s < 16 then
        phaseChar 4 (G₁ n r - G₂ n ⟨r.val + s, hr⟩)
      else 0) =
    setCrossCorr 4 4 16 G₁ G₂ (s : ℤ) := by
  rw [setCrossCorr_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg s)]
  let term : ℕ → ℂ := fun i ↦
    if h : i + s < 16 then
      phaseChar 4 (G₁ n ⟨i, by omega⟩ - G₂ n ⟨i + s, h⟩)
    else 0
  have hL : (∑ r : Fin 16,
      if hr : r.val + s < 16 then
        phaseChar 4 (G₁ n r - G₂ n ⟨r.val + s, hr⟩)
      else 0) = ∑ i ∈ Finset.range 16, term i :=
    Fin.sum_univ_eq_sum_range term 16
  have hR : (∑ i ∈ Finset.range (16 - (s : ℤ).toNat),
      if h : i + (s : ℤ).toNat < 16 then
        phaseChar 4 (G₁ n ⟨i, by omega⟩ - G₂ n ⟨i + (s : ℤ).toNat, h⟩)
      else 0) = ∑ i ∈ Finset.range (16 - s), term i := rfl
  rw [hL, hR]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi2 ↦ ?_
  rw [Finset.mem_range] at hi2
  exact dite_eq_right (by omega)

private lemma low16_wrap_sum (G₁ G₂ : Fin 4 → Fin 16 → ZMod 4) (s : ℕ) (hs : s < 16) :
    (∑ n : Fin 4, ∑ r : Fin 16,
      if 16 ≤ r.val + s then
        phaseChar 4 (G₁ n r - G₂ n ⟨r.val + s - 16, by omega⟩)
      else 0) =
    star (setCrossCorr 4 4 16 G₂ G₁ (16 - (s : ℤ))) := by
  let s' := 16 - s
  have hs'_eq : (16 : ℤ) - (s : ℤ) = (s' : ℤ) := by omega
  rw [hs'_eq, setCrossCorr_def, star_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg s'), star_sum]
  let term : ℕ → ℂ := fun i ↦
    if hi : i < 16 then
      if 16 ≤ i + s then
        phaseChar 4 (G₁ n ⟨i, hi⟩ - G₂ n ⟨i + s - 16, by omega⟩)
      else 0
    else 0
  have hL : (∑ r : Fin 16,
      if 16 ≤ r.val + s then
        phaseChar 4 (G₁ n r - G₂ n ⟨r.val + s - 16, by omega⟩)
      else 0) = ∑ i ∈ Finset.range 16, term i := by
    rw [← Fin.sum_univ_eq_sum_range term 16]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [term]
    rw [dite_eq_left r.isLt]
  have hsplit_sum : ∑ i ∈ Finset.range 16, term i =
      ∑ i ∈ Finset.range s', term i + ∑ j ∈ Finset.range s, term (s' + j) := by
    have h16_split : (16 : ℕ) = s' + s := by omega
    rw [h16_split, Finset.sum_range_add]
  rw [hL, hsplit_sum]
  have hzero : ∑ i ∈ Finset.range s', term i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    dsimp only [term]
    rw [dite_eq_left (by omega), ite_eq_right (by omega)]
  have hrange_eq : 16 - (s' : ℤ).toNat = s := by
    have hto : (s' : ℤ).toNat = s' := rfl
    omega
  rw [hzero, zero_add, hrange_eq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hto : (s' : ℤ).toNat = s' := rfl
  have hj16 : s' + j < 16 := by omega
  have hj_ge : 16 ≤ s' + j + s := by omega
  have hj_lt : j + (s' : ℤ).toNat < 16 := by omega
  dsimp only [term]
  rw [dite_eq_left hj16, ite_eq_left hj_ge, dite_eq_left hj_lt,
    star_phaseChar, neg_sub]
  congr 1
  have h1 : (⟨s' + j, hj16⟩ : Fin 16) = ⟨j + (s' : ℤ).toNat, hj_lt⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨s' + j + s - 16, by omega⟩ : Fin 16) = ⟨j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]

private lemma block64_setCrossCorr_nonneg (F₁ F₂ : Fin 4 → Fin 64 → ZMod 4)
    (G₁ G₂ : Fin 4 → Fin 16 → ZMod 4) (u₁ u₂ : Fin 4 → ZMod 4)
    (hF₁ : ∀ (n : Fin 4) (e : Fin 4) (r : Fin 16),
      F₁ n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ = G₁ n r + u₁ e)
    (hF₂ : ∀ (n : Fin 4) (e : Fin 4) (r : Fin 16),
      F₂ n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ = G₂ n r + u₂ e)
    (k s : ℕ) (hk : k < 4) (hs : s < 16) :
    setCrossCorr 4 4 64 F₁ F₂ ((16 * k + s : ℕ) : ℤ) =
      highNonnegSum u₁ u₂ k * setCrossCorr 4 4 16 G₁ G₂ (s : ℤ) +
      highWrapSum u₁ u₂ k *
        star (setCrossCorr 4 4 16 G₂ G₁ (16 - (s : ℤ))) := by
  let τ := 16 * k + s
  rw [setCrossCorr_def]
  have hterm_n : ∀ n : Fin 4,
      aperiodicCrossCorr 4 64 (F₁ n) (F₂ n) (τ : ℤ) =
      ∑ e : Fin 4, ∑ r : Fin 16,
        if h : e.val * 16 + r.val + τ < 64 then
          phaseChar 4
            (F₁ n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ -
             F₂ n ⟨e.val * 16 + r.val + τ, h⟩)
        else 0 := by
    intro n
    let term64 : ℕ → ℂ := fun i ↦
      if h : i + τ < 64 then
        phaseChar 4 (F₁ n ⟨i, by omega⟩ - F₂ n ⟨i + τ, h⟩)
      else 0
    have h1 : aperiodicCrossCorr 4 64 (F₁ n) (F₂ n) (τ : ℤ) =
        ∑ i ∈ Finset.range 64, term64 i := by
      rw [aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg τ)]
      have hR : (∑ i ∈ Finset.range (64 - (τ : ℤ).toNat),
          if h : i + (τ : ℤ).toNat < 64 then
            phaseChar 4 (F₁ n ⟨i, by omega⟩ - F₂ n ⟨i + (τ : ℤ).toNat, h⟩)
          else 0) = ∑ i ∈ Finset.range (64 - τ), term64 i := rfl
      rw [hR]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi2 ↦ ?_
      rw [Finset.mem_range] at hi2
      exact dite_eq_right (by omega)
    rw [h1, ← Fin.sum_univ_eq_sum_range term64 64]
    refine Eq.trans
      (Fintype.sum_equiv block64Equiv
        (fun p : Fin 4 × Fin 16 ↦ term64 (p.1.val * 16 + p.2.val))
        (fun x : Fin 64 ↦ term64 x.val) fun _ ↦ rfl).symm ?_
    exact Fintype.sum_prod_type (fun p : Fin 4 × Fin 16 ↦ term64 (p.1.val * 16 + p.2.val))
  dsimp only [τ] at hterm_n
  simp_rw [hterm_n]
  have hsplit_er : ∀ (n : Fin 4) (e : Fin 4) (r : Fin 16),
      (if h : e.val * 16 + r.val + τ < 64 then
        phaseChar 4
          (F₁ n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ -
           F₂ n ⟨e.val * 16 + r.val + τ, h⟩)
      else 0) =
      (if he : e.val + k < 4 then
        phaseChar 4 (u₁ e - u₂ ⟨e.val + k, he⟩) else 0) *
      (if hr : r.val + s < 16 then
        phaseChar 4 (G₁ n r - G₂ n ⟨r.val + s, hr⟩) else 0) +
      (if he : e.val + k + 1 < 4 then
        phaseChar 4 (u₁ e - u₂ ⟨e.val + k + 1, he⟩) else 0) *
      (if 16 ≤ r.val + s then
        phaseChar 4 (G₁ n r - G₂ n ⟨r.val + s - 16, by omega⟩) else 0) := by
    intro n e r
    by_cases hr : r.val + s < 16
    · rw [dite_eq_left hr, ite_eq_right (by omega : ¬ (16 ≤ r.val + s)), mul_zero, add_zero]
      by_cases he : e.val + k < 4
      · have hlt : e.val * 16 + r.val + τ < 64 := by dsimp [τ]; omega
        rw [dite_eq_left hlt, dite_eq_left he]
        have hidx : (⟨e.val * 16 + r.val + τ, hlt⟩ : Fin 64) =
            ⟨(⟨e.val + k, he⟩ : Fin 4).val * 16 + (⟨r.val + s, hr⟩ : Fin 16).val,
              by dsimp; omega⟩ := by ext; dsimp [τ]; omega
        rw [hidx, hF₁ n e r, hF₂ n ⟨e.val + k, he⟩ ⟨r.val + s, hr⟩,
          ← phaseChar_add]
        congr 1; ring
      · have hnot : ¬ (e.val * 16 + r.val + τ < 64) := by dsimp [τ]; omega
        rw [dite_eq_right hnot, dite_eq_right he, zero_mul]
    · have hr' : 16 ≤ r.val + s := by omega
      rw [dite_eq_right hr, ite_eq_left hr', mul_zero, zero_add]
      by_cases he : e.val + k + 1 < 4
      · have hlt : e.val * 16 + r.val + τ < 64 := by dsimp [τ]; omega
        rw [dite_eq_left hlt, dite_eq_left he]
        have hidx : (⟨e.val * 16 + r.val + τ, hlt⟩ : Fin 64) =
            ⟨(⟨e.val + k + 1, he⟩ : Fin 4).val * 16 +
              (⟨r.val + s - 16, by omega⟩ : Fin 16).val, by dsimp; omega⟩ := by
          ext; dsimp [τ]; omega
        rw [hidx, hF₁ n e r, hF₂ n ⟨e.val + k + 1, he⟩ ⟨r.val + s - 16, by omega⟩,
          ← phaseChar_add]
        congr 1; ring
      · have hnot : ¬ (e.val * 16 + r.val + τ < 64) := by dsimp [τ]; omega
        rw [dite_eq_right hnot, dite_eq_right he, zero_mul]
  dsimp only [τ] at hsplit_er
  simp_rw [hsplit_er, Finset.sum_add_distrib]
  congr 1
  · rw [← low16_nonneg_sum G₁ G₂ s, Finset.sum_comm]
    dsimp only [highNonnegSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
  · rw [← low16_wrap_sum G₁ G₂ s hs, Finset.sum_comm]
    dsimp only [highWrapSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]

private lemma example44Family_block_3 (n : Fin 4) (e : Fin 4) (r : Fin 16) :
    example44Family 3 n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ =
      example44LowCCC 3 n r + example44High ![2, 0, 3] 0 e := by
  have h := example44_general_block ![2, 0, 3] 3 n e r
  have hp0 : (⟨(3 : Fin 16).val % 4, by omega⟩ : Fin 4) = 3 := by decide
  have hp1 : ((((3 : Fin 16).val / 4) % 4 : ℕ) : ZMod 4) = 0 := by decide
  rwa [hp0, hp1] at h

private lemma example44Family_block_10 (n : Fin 4) (e : Fin 4) (r : Fin 16) :
    example44Family 10 n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ =
      example44LowCCC 2 n r + example44High ![2, 0, 3] 2 e := by
  have h := example44_general_block ![2, 0, 3] 10 n e r
  have hp0 : (⟨(10 : Fin 16).val % 4, by omega⟩ : Fin 4) = 2 := by decide
  have hp1 : ((((10 : Fin 16).val / 4) % 4 : ℕ) : ZMod 4) = 2 := by decide
  rwa [hp0, hp1] at h

private lemma example44Fig1Family_block_3 (n : Fin 4) (e : Fin 4) (r : Fin 16) :
    example44Fig1Family 3 n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ =
      example44LowCCC 3 n r + example44High ![2, 1, 1] 0 e := by
  have h := example44_general_block ![2, 1, 1] 3 n e r
  have hp0 : (⟨(3 : Fin 16).val % 4, by omega⟩ : Fin 4) = 3 := by decide
  have hp1 : ((((3 : Fin 16).val / 4) % 4 : ℕ) : ZMod 4) = 0 := by decide
  rwa [hp0, hp1] at h

private lemma example44Fig1Family_block_10 (n : Fin 4) (e : Fin 4) (r : Fin 16) :
    example44Fig1Family 10 n ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ =
      example44LowCCC 2 n r + example44High ![2, 1, 1] 2 e := by
  have h := example44_general_block ![2, 1, 1] 10 n e r
  have hp0 : (⟨(10 : Fin 16).val % 4, by omega⟩ : Fin 4) = 2 := by decide
  have hp1 : ((((10 : Fin 16).val / 4) % 4 : ℕ) : ZMod 4) = 2 := by decide
  rwa [hp0, hp1] at h

private lemma example44_F3_F10_nonneg (k s : ℕ) (hk : k < 4) (hs : s < 16) :
    setCrossCorr 4 4 64 (example44Family 3) (example44Family 10)
      ((16 * k + s : ℕ) : ℤ) = 0 := by
  rw [block64_setCrossCorr_nonneg _ _ (example44LowCCC 3) (example44LowCCC 2) _ _
    example44Family_block_3 example44Family_block_10 k s hk hs,
    example44LowCCC_crossCorr_eq_zero (by decide),
    example44LowCCC_crossCorr_eq_zero (by decide), star_zero, mul_zero, mul_zero, add_zero]

private lemma example44_F10_F3_nonneg (k s : ℕ) (hk : k < 4) (hs : s < 16) :
    setCrossCorr 4 4 64 (example44Family 10) (example44Family 3)
      ((16 * k + s : ℕ) : ℤ) = 0 := by
  rw [block64_setCrossCorr_nonneg _ _ (example44LowCCC 2) (example44LowCCC 3) _ _
    example44Family_block_10 example44Family_block_3 k s hk hs,
    example44LowCCC_crossCorr_eq_zero (by decide),
    example44LowCCC_crossCorr_eq_zero (by decide), star_zero, mul_zero, mul_zero, add_zero]

private lemma example44Fig1_F3_F10_nonneg (k s : ℕ) (hk : k < 4) (hs : s < 16) :
    setCrossCorr 4 4 64 (example44Fig1Family 3) (example44Fig1Family 10)
      ((16 * k + s : ℕ) : ℤ) = 0 := by
  rw [block64_setCrossCorr_nonneg _ _ (example44LowCCC 3) (example44LowCCC 2) _ _
    example44Fig1Family_block_3 example44Fig1Family_block_10 k s hk hs,
    example44LowCCC_crossCorr_eq_zero (by decide),
    example44LowCCC_crossCorr_eq_zero (by decide), star_zero, mul_zero, mul_zero, add_zero]

private lemma example44Fig1_F10_F3_nonneg (k s : ℕ) (hk : k < 4) (hs : s < 16) :
    setCrossCorr 4 4 64 (example44Fig1Family 10) (example44Fig1Family 3)
      ((16 * k + s : ℕ) : ℤ) = 0 := by
  rw [block64_setCrossCorr_nonneg _ _ (example44LowCCC 2) (example44LowCCC 3) _ _
    example44Fig1Family_block_10 example44Fig1Family_block_3 k s hk hs,
    example44LowCCC_crossCorr_eq_zero (by decide),
    example44LowCCC_crossCorr_eq_zero (by decide), star_zero, mul_zero, mul_zero, add_zero]

/-- The sequence-set cross-correlation between `example44Family 3` and `example44Family 10`
vanishes identically across all shifts $|\tau| < 64$. -/
theorem example_4_4_crossCorr_F3_F10 :
    ∀ τ : ℤ, |τ| < 64 →
      setCrossCorr 4 4 64 (example44Family 3) (example44Family 10) τ = 0 := by
  intro τ hτ
  by_cases hnonneg : 0 ≤ τ
  · rw [abs_of_nonneg hnonneg] at hτ
    have hτeq : τ = ((16 * (τ.toNat / 16) + τ.toNat % 16 : ℕ) : ℤ) := by omega
    rw [hτeq]
    exact example44_F3_F10_nonneg (τ.toNat / 16) (τ.toNat % 16) (by omega) (by omega)
  · have hneg : τ < 0 := not_le.mp hnonneg
    rw [abs_of_neg hneg] at hτ
    have hτeq : τ = -((16 * ((-τ).toNat / 16) + (-τ).toNat % 16 : ℕ) : ℤ) := by omega
    rw [hτeq, setCrossCorr_neg,
      example44_F10_F3_nonneg ((-τ).toNat / 16) ((-τ).toNat % 16) (by omega) (by omega),
      star_zero]

/-- The sequence-set cross-correlation between `example44Fig1Family 3` and `example44Fig1Family 10`
also vanishes identically across all shifts $|\tau| < 64$ (Figure 2). -/
theorem example_4_4_fig1_crossCorr_F3_F10 :
    ∀ τ : ℤ, |τ| < 64 →
      setCrossCorr 4 4 64
        (example44Fig1Family 3) (example44Fig1Family 10) τ = 0 := by
  intro τ hτ
  by_cases hnonneg : 0 ≤ τ
  · rw [abs_of_nonneg hnonneg] at hτ
    have hτeq : τ = ((16 * (τ.toNat / 16) + τ.toNat % 16 : ℕ) : ℤ) := by omega
    rw [hτeq]
    exact example44Fig1_F3_F10_nonneg (τ.toNat / 16) (τ.toNat % 16) (by omega) (by omega)
  · have hneg : τ < 0 := not_le.mp hnonneg
    rw [abs_of_neg hneg] at hτ
    have hτeq : τ = -((16 * ((-τ).toNat / 16) + (-τ).toNat % 16 : ℕ) : ℤ) := by omega
    rw [hτeq, setCrossCorr_neg,
      example44Fig1_F10_F3_nonneg ((-τ).toNat / 16) ((-τ).toNat % 16) (by omega) (by omega),
      star_zero]

private lemma example44_fig1_nonneg (k s : ℕ) (hk : k < 4) (hs : s < 16) :
    setCrossCorr 4 4 64 (example44Fig1Family 3) (example44Fig1Family 3)
      ((16 * k + s : ℕ) : ℤ) =
      highNonnegSum (example44High ![2, 1, 1] 0) (example44High ![2, 1, 1] 0) k *
        setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3) (s : ℤ) +
      highWrapSum (example44High ![2, 1, 1] 0) (example44High ![2, 1, 1] 0) k *
        star (setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3)
          (16 - (s : ℤ))) :=
  block64_setCrossCorr_nonneg _ _ (example44LowCCC 3) (example44LowCCC 3) _ _
    example44Fig1Family_block_3 example44Fig1Family_block_3 k s hk hs

private lemma example44_fig1_other_nonneg (k s : ℕ) (hk : k < 4) (hs : s < 16)
    (hne : 16 * k + s ≠ 0 ∧ 16 * k + s ≠ 16 ∧ 16 * k + s ≠ 48) :
    setCrossCorr 4 4 64 (example44Fig1Family 3) (example44Fig1Family 3)
      ((16 * k + s : ℕ) : ℤ) = 0 := by
  rw [example44_fig1_nonneg k s hk hs]
  by_cases hs0 : s = 0
  · subst hs0
    have hk2 : k = 2 := by omega
    subst hk2
    have hhi1 :
        highNonnegSum (example44High ![2, 1, 1] 0) (example44High ![2, 1, 1] 0) 2 = 0 := by
      have h0 : example44High ![2, 1, 1] 0 0 - example44High ![2, 1, 1] 0 2 = 0 := by decide
      have h1 : example44High ![2, 1, 1] 0 1 - example44High ![2, 1, 1] 0 3 = 2 := by decide
      rw [highNonnegSum_two, h0, h1, phaseChar_zero, phaseChar_four_two]
      ring
    have hwrap0 :
        setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3)
          (16 - ((0 : ℕ) : ℤ)) = 0 :=
      example44LowCCC_autoCorr_of_ne_zero 3 (by omega)
    rw [hhi1, hwrap0, star_zero, zero_mul, mul_zero, add_zero]
  · rw [example44LowCCC_autoCorr_of_ne_zero 3 (by omega),
      example44LowCCC_autoCorr_of_ne_zero 3 (by omega),
      star_zero, mul_zero, mul_zero, add_zero]

/-- For `example44Fig1Family 3`, the aperiodic autocorrelation achieves $256$ at $\tau = 0$, $64$
at $\tau = \pm 16$, $-64$ at $\tau = \pm 48$, and $0$ at all remaining shifts $|\tau| < 64$. -/
theorem example_4_4_fig1_autoCorr :
    setAutoCorr 4 4 64 (example44Fig1Family 3) 0 = 256 ∧
    setAutoCorr 4 4 64 (example44Fig1Family 3) 16 = 64 ∧
    setAutoCorr 4 4 64 (example44Fig1Family 3) (-16) = 64 ∧
    setAutoCorr 4 4 64 (example44Fig1Family 3) 48 = -64 ∧
    setAutoCorr 4 4 64 (example44Fig1Family 3) (-48) = -64 ∧
    (∀ τ : ℤ, |τ| < 64 → τ ≠ 0 → τ ≠ 16 → τ ≠ -16 → τ ≠ 48 → τ ≠ -48 →
      setAutoCorr 4 4 64 (example44Fig1Family 3) τ = 0) := by
  have hlow0 :
      setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3)
        ((0 : ℕ) : ℤ) = 64 := example44LowCCC_autoCorr_zero 3
  have hw0 :
      setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3)
        (16 - ((0 : ℕ) : ℤ)) = 0 := example44LowCCC_autoCorr_of_ne_zero 3 (by omega)
  have hhi1 : highNonnegSum (example44High ![2, 1, 1] 0) (example44High ![2, 1, 1] 0) 1 = 1 := by
    have h0 : example44High ![2, 1, 1] 0 0 - example44High ![2, 1, 1] 0 1 = 0 := by decide
    have h1 : example44High ![2, 1, 1] 0 1 - example44High ![2, 1, 1] 0 2 = 0 := by decide
    have h2 : example44High ![2, 1, 1] 0 2 - example44High ![2, 1, 1] 0 3 = 2 := by decide
    rw [highNonnegSum_one, h0, h1, h2, phaseChar_zero, phaseChar_four_two]
    ring
  have hhi3 :
      highNonnegSum (example44High ![2, 1, 1] 0) (example44High ![2, 1, 1] 0) 3 = -1 := by
    have h0 : example44High ![2, 1, 1] 0 0 - example44High ![2, 1, 1] 0 3 = 2 := by decide
    rw [highNonnegSum_three, h0, phaseChar_four_two]
  have h16 : setAutoCorr 4 4 64 (example44Fig1Family 3) 16 = 64 := by
    rw [setAutoCorr_def]
    have h := example44_fig1_nonneg 1 0 (by decide) (by decide)
    rw [hhi1, hlow0, hw0, star_zero] at h
    simpa using h
  have h48 : setAutoCorr 4 4 64 (example44Fig1Family 3) 48 = -64 := by
    rw [setAutoCorr_def]
    have h := example44_fig1_nonneg 3 0 (by decide) (by decide)
    rw [hhi3, hlow0, hw0, star_zero] at h
    simpa using h
  refine ⟨by norm_num [setAutoCorr_zero], h16, ?_, h48, ?_, ?_⟩
  · rw [setAutoCorr_neg, h16]; norm_num
  · rw [setAutoCorr_neg, h48]; norm_num
  · intro τ hτ h0 h16' hm16 h48' hm48
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg] at hτ
      have hτeq : τ = -((16 * ((-τ).toNat / 16) + (-τ).toNat % 16 : ℕ) : ℤ) := by omega
      rw [hτeq, setAutoCorr_neg, setAutoCorr_def,
        example44_fig1_other_nonneg ((-τ).toNat / 16) ((-τ).toNat % 16)
          (by omega) (by omega) (by omega), star_zero]
    · exact absurd rfl h0
    · rw [abs_of_pos hpos] at hτ
      have hτeq : τ = ((16 * (τ.toNat / 16) + τ.toNat % 16 : ℕ) : ℤ) := by omega
      rw [hτeq, setAutoCorr_def,
        example44_fig1_other_nonneg (τ.toNat / 16) (τ.toNat % 16)
          (by omega) (by omega) (by omega)]

private def printedF3Block16 : Fin 4 → Fin 16 → ZMod 4
  | ⟨0, _⟩ => ![1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2, 3, 3, 1, 1]
  | ⟨1, _⟩ => ![1, 2, 1, 2, 2, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 0]
  | ⟨2, _⟩ => ![1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 1, 1, 3, 3]
  | ⟨3, _⟩ => ![1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2]

private def printedF10Block16 : Fin 4 → Fin 16 → ZMod 4
  | ⟨0, _⟩ => ![1, 1, 3, 3, 1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2]
  | ⟨1, _⟩ => ![1, 1, 3, 3, 2, 3, 2, 3, 1, 3, 3, 1, 2, 1, 2, 1]
  | ⟨2, _⟩ => ![1, 1, 3, 3, 3, 0, 3, 0, 3, 1, 1, 3, 1, 0, 1, 0]
  | ⟨3, _⟩ => ![1, 1, 3, 3, 0, 1, 0, 1, 1, 3, 3, 1, 0, 3, 0, 3]

/-- Verbatim $4 \times 64$ sequence matrix displayed for $\mathcal{F}^3$ in Example 4.4 of
`cc.tex` (lines 417–423). -/
def printedF3 : Fin 4 → Fin 64 → ZMod 4
  | ⟨0, _⟩ => ![
      1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2, 3, 3, 1, 1,
      1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2, 3, 3, 1, 1,
      1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2, 3, 3, 1, 1,
      1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2, 3, 3, 1, 1]
  | ⟨1, _⟩ => ![
      1, 2, 1, 2, 2, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 0,
      1, 2, 1, 2, 2, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 0,
      1, 2, 1, 2, 2, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 0,
      1, 2, 1, 2, 2, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 0]
  | ⟨2, _⟩ => ![
      1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 1, 1, 3, 3,
      1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 1, 1, 3, 3,
      1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 1, 1, 3, 3,
      1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 1, 1, 3, 3]
  | ⟨3, _⟩ => ![
      1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2,
      1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2,
      1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2,
      1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2]

/-- Verbatim $4 \times 64$ sequence matrix displayed for $\mathcal{F}^{10}$ in Example 4.4 of
`cc.tex` (lines 430–436). -/
def printedF10 : Fin 4 → Fin 64 → ZMod 4
  | ⟨0, _⟩ => ![
      1, 1, 3, 3, 1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2,
      3, 3, 1, 1, 3, 0, 3, 0, 1, 3, 3, 1, 1, 0, 1, 0,
      1, 1, 3, 3, 1, 2, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2,
      3, 3, 1, 1, 3, 0, 3, 0, 1, 3, 3, 1, 1, 0, 1, 0]
  | ⟨1, _⟩ => ![
      1, 1, 3, 3, 2, 3, 2, 3, 1, 3, 3, 1, 2, 1, 2, 1,
      3, 3, 1, 1, 0, 1, 0, 1, 3, 1, 1, 3, 0, 3, 0, 3,
      1, 1, 3, 3, 2, 3, 2, 3, 1, 3, 3, 1, 2, 1, 2, 1,
      3, 3, 1, 1, 0, 1, 0, 1, 3, 1, 1, 3, 0, 3, 0, 3]
  | ⟨2, _⟩ => ![
      1, 1, 3, 3, 3, 0, 3, 0, 3, 1, 1, 3, 1, 0, 1, 0,
      3, 3, 1, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2,
      1, 1, 3, 3, 3, 0, 3, 0, 3, 1, 1, 3, 1, 0, 1, 0,
      3, 3, 1, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 2]
  | ⟨3, _⟩ => ![
      1, 1, 3, 3, 0, 1, 0, 1, 1, 3, 3, 1, 0, 3, 0, 3,
      3, 3, 1, 1, 2, 3, 2, 3, 3, 1, 1, 3, 2, 1, 2, 1,
      1, 1, 3, 3, 0, 1, 0, 1, 1, 3, 3, 1, 0, 3, 0, 3,
      3, 3, 1, 1, 2, 3, 2, 3, 3, 1, 1, 3, 2, 1, 2, 1]

private lemma printedF3_eq_block16 (n : Fin 4) (i : Fin 64) :
    printedF3 n i = printedF3Block16 n ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases n
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide

private lemma printedF10_eq_block16 (n : Fin 4) (i : Fin 64) :
    printedF10 n i = printedF10Block16 n ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ +
      2 * ((i.val / 16 : ℕ) : ZMod 4) := by
  fin_cases n
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide

private def evalExample44 (h3 : Fin 3 → ZMod 4) (p : Fin 16) (n : Fin 4) (i : Fin 64) :
    ZMod 4 :=
  example44LowCCC ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩ n
    ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ +
  example44High h3 (((p.val / 4) % 4 : ℕ) : ZMod 4) ⟨i.val / 16, by omega⟩

private lemma example44Family_eq_eval (p : Fin 16) (n : Fin 4) (i : Fin 64) :
    example44Family p n i = evalExample44 ![2, 0, 3] p n i := by
  dsimp only [evalExample44]
  let e : Fin 4 := ⟨i.val / 16, by omega⟩
  let r : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have hi : i = ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ := by
    ext; dsimp [e, r]; omega
  conv_lhs => rw [hi]
  exact example44_general_block ![2, 0, 3] p n e r

private lemma example44Fig1Family_eq_eval (p : Fin 16) (n : Fin 4) (i : Fin 64) :
    example44Fig1Family p n i = evalExample44 ![2, 1, 1] p n i := by
  dsimp only [evalExample44]
  let e : Fin 4 := ⟨i.val / 16, by omega⟩
  let r : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have hi : i = ⟨e.val * 16 + r.val, by have := e.isLt; have := r.isLt; omega⟩ := by
    ext; dsimp [e, r]; omega
  conv_lhs => rw [hi]
  exact example44_general_block ![2, 1, 1] p n e r

private lemma example44LowCCC_eq_explicit (p₀ n : Fin 4) (r : Fin 16) :
    example44LowCCC p₀ n r =
      let x : Fin 2 → ZMod 4 := fun s ↦ ((r.val / 4 ^ s.val : ℕ) : ZMod 4)
      (∑ α : Fin 1, ∑ β : Fin 1,
        (1 : ZMod 4) * x (example44Equiv ⟨α, ⟨β.val, by omega⟩⟩) *
          x (example44Equiv ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      (∑ u : Fin 2, ∑ l : Fin 3, example44LowUnivar u l * x u ^ (l.val + 1)) + 1 +
      (∑ α : Fin 1, ((n.val / 4 ^ α.val : ℕ) : ZMod 4) *
        x (example44Equiv ⟨α, ⟨0, by decide⟩⟩)) +
      1 * (∑ α : Fin 1, ((p₀.val / 4 ^ α.val : ℕ) : ZMod 4) *
        x (example44Equiv ⟨α, ⟨2 - 1, by decide⟩⟩)) := by
  dsimp only [example44LowCCC]
  simp only [ebfSeq_apply, cccMemberEBFWithScale_apply, cccBaseEBF_apply,
    qDigits_apply, qDigit_def]

private lemma printed_x2_shift_F3 (n : Fin 4) (r : Fin 16) :
    printedF3Block16 n r =
      example44LowCCC 3 n r + (if (r.val / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) := by
  rw [example44LowCCC_eq_explicit]
  fin_cases n <;> fin_cases r <;> decide

private lemma printed_x2_shift_F10 (n : Fin 4) (r : Fin 16) :
    printedF10Block16 n r =
      example44LowCCC 2 n r + (if (r.val / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) := by
  rw [example44LowCCC_eq_explicit]
  fin_cases n <;> fin_cases r <;> decide

private lemma printedF3_eq (n : Fin 4) (i : Fin 64) :
    printedF3 n i =
      example44LowCCC 3 n ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ +
      (![0, 0, 0, 0] : Fin 4 → ZMod 4) ⟨i.val / 16, by omega⟩ +
      (if ((i.val % 16) / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) := by
  rw [printedF3_eq_block16, printed_x2_shift_F3]
  have hz : ∀ e : Fin 4, (![0, 0, 0, 0] : Fin 4 → ZMod 4) e = 0 := fun e ↦ by
    fin_cases e <;> rfl
  rw [hz ⟨i.val / 16, by omega⟩]
  ring

private lemma printedF10_eq (n : Fin 4) (i : Fin 64) :
    printedF10 n i =
      example44LowCCC 2 n ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ +
      (![0, 2, 0, 2] : Fin 4 → ZMod 4) ⟨i.val / 16, by omega⟩ +
      (if ((i.val % 16) / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) := by
  rw [printedF10_eq_block16, printed_x2_shift_F10]
  have he : ∀ e : Fin 4, (![0, 2, 0, 2] : Fin 4 → ZMod 4) e = 2 * (e.val : ZMod 4) :=
    fun e ↦ by fin_cases e <;> decide
  rw [he ⟨i.val / 16, by omega⟩]
  dsimp only
  ring

private lemma card_mismatch_eval_eq (h3 : Fin 3 → ZMod 4) (p : Fin 16)
    (P : Fin 4 → Fin 64 → ZMod 4) (uP : Fin 4 → ZMod 4)
    (hP : ∀ n i, P n i = example44LowCCC ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩ n
      ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ + uP ⟨i.val / 16, by omega⟩ +
      (if ((i.val % 16) / 4 : ℕ) = 2 then (2 : ZMod 4) else 0)) :
    ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
      (fun x ↦ evalExample44 h3 p x.1 x.2 ≠ P x.1 x.2)).card =
    4 * ∑ e : Fin 4, ∑ r : Fin 16,
      if example44High h3 (((p.val / 4) % 4 : ℕ) : ZMod 4) e ≠
          uP e + (if (r.val / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) then 1 else 0 := by
  let p₁ : ZMod 4 := (((p.val / 4) % 4 : ℕ) : ZMod 4)
  have hcard : ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
      (fun x ↦ evalExample44 h3 p x.1 x.2 ≠ P x.1 x.2)).card =
      ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 16)).filter (fun y ↦
        example44High h3 p₁ y.2.1 ≠
          uP y.2.1 + (if (y.2.2.val / 4 : ℕ) = 2 then (2 : ZMod 4) else 0))).card := by
    refine Finset.card_bij'
      (fun x _ ↦ (x.1, ⟨x.2.val / 16, by omega⟩, ⟨x.2.val % 16, by omega⟩))
      (fun y _ ↦ (y.1, ⟨y.2.1.val * 16 + y.2.2.val,
        by have := y.2.1.isLt; have := y.2.2.isLt; omega⟩))
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      (fun x _ ↦ Prod.ext rfl (Fin.ext (by dsimp; omega)))
      (fun y _ ↦ Prod.ext rfl (Prod.ext
        (Fin.ext (by dsimp; have := y.2.2.isLt; omega))
        (Fin.ext (by dsimp; have := y.2.2.isLt; omega))))
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with ⟨_, hne⟩
      rw [hP] at hne
      dsimp only [evalExample44, p₁] at hne ⊢
      intro heq
      apply hne
      rw [heq]
      ring
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hy with ⟨_, hne⟩
      dsimp only
      rw [hP]
      dsimp only [evalExample44]
      have hdiv : (y.2.1.val * 16 + y.2.2.val) / 16 = y.2.1.val := by
        have := y.2.2.isLt; omega
      have hmod : (y.2.1.val * 16 + y.2.2.val) % 16 = y.2.2.val := by
        have := y.2.2.isLt; omega
      have hdiv_fin : (⟨(y.2.1.val * 16 + y.2.2.val) / 16, by omega⟩ : Fin 4) = y.2.1 :=
        Fin.ext hdiv
      intro heq
      apply hne
      have heq' : example44High h3 p₁ ⟨(y.2.1.val * 16 + y.2.2.val) / 16, by omega⟩ =
          uP ⟨(y.2.1.val * 16 + y.2.2.val) / 16, by omega⟩ +
            (if ((y.2.1.val * 16 + y.2.2.val) % 16) / 4 = 2 then (2 : ZMod 4) else 0) := by
        have : example44LowCCC ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩ y.1
              ⟨(y.2.1.val * 16 + y.2.2.val) % 16, Nat.mod_lt _ (by decide)⟩ +
            example44High h3 p₁ ⟨(y.2.1.val * 16 + y.2.2.val) / 16, by omega⟩ =
            example44LowCCC ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩ y.1
              ⟨(y.2.1.val * 16 + y.2.2.val) % 16, Nat.mod_lt _ (by decide)⟩ +
            (uP ⟨(y.2.1.val * 16 + y.2.2.val) / 16, by omega⟩ +
              (if ((y.2.1.val * 16 + y.2.2.val) % 16) / 4 = 2 then (2 : ZMod 4) else 0)) := by
          rw [← add_assoc]
          exact heq
        exact add_left_cancel this
      rwa [hdiv_fin, hmod] at heq'
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, p₁]
  rw [Fin.sum_univ_four]
  ring

/-- For `example44Family` with $(h_{3,1}, h_{3,2}, h_{3,3}) = (2, 0, 3)$, the out-of-zone
autocorrelations at shifts $16$ and $48$ equal $64 i$ (neither equals $64$ or $-64$), and at
$(n, i) = (0, 8)$ both `example44Family` and `example44Fig1Family` evaluate to $1$ whereas
`printedF3 0 8 = 3`. -/
theorem example_4_4_literal_discrepancy :
    setAutoCorr 4 4 64 (example44Family 3) 16 = 64 * Complex.I ∧
    setAutoCorr 4 4 64 (example44Family 3) 16 ≠ 64 ∧
    setAutoCorr 4 4 64 (example44Family 3) 48 = 64 * Complex.I ∧
    setAutoCorr 4 4 64 (example44Family 3) 48 ≠ -64 ∧
    example44Family 3 0 8 = 1 ∧
    example44Fig1Family 3 0 8 = 1 ∧
    printedF3 0 8 = 3 := by
  have hlow0 :
      setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3)
        ((0 : ℕ) : ℤ) = 64 := example44LowCCC_autoCorr_zero 3
  have hw0 :
      setCrossCorr 4 4 16 (example44LowCCC 3) (example44LowCCC 3)
        (16 - ((0 : ℕ) : ℤ)) = 0 := example44LowCCC_autoCorr_of_ne_zero 3 (by omega)
  have hhi1 : highNonnegSum (example44High ![2, 0, 3] 0) (example44High ![2, 0, 3] 0) 1 =
      Complex.I := by
    have h0 : example44High ![2, 0, 3] 0 0 - example44High ![2, 0, 3] 0 1 = 3 := by decide
    have h1' : example44High ![2, 0, 3] 0 1 - example44High ![2, 0, 3] 0 2 = 1 := by decide
    have h2 : example44High ![2, 0, 3] 0 2 - example44High ![2, 0, 3] 0 3 = 1 := by decide
    rw [highNonnegSum_one, h0, h1', h2, phaseChar_four_one,
      phaseChar_four_three]
    ring
  have hhi3 : highNonnegSum (example44High ![2, 0, 3] 0) (example44High ![2, 0, 3] 0) 3 =
      Complex.I := by
    have h0 : example44High ![2, 0, 3] 0 0 - example44High ![2, 0, 3] 0 3 = 1 := by decide
    rw [highNonnegSum_three, h0, phaseChar_four_one]
  have h16 : setAutoCorr 4 4 64 (example44Family 3) 16 = 64 * Complex.I := by
    rw [setAutoCorr_def]
    have h := block64_setCrossCorr_nonneg _ _ (example44LowCCC 3) (example44LowCCC 3) _ _
      example44Family_block_3 example44Family_block_3 1 0 (by decide) (by decide)
    rw [hhi1, hlow0, hw0, star_zero] at h
    simpa [mul_comm] using h
  have h16_ne : setAutoCorr 4 4 64 (example44Family 3) 16 ≠ 64 := by
    rw [h16]; intro h; have him := congrArg Complex.im h; simp at him
  have h48 : setAutoCorr 4 4 64 (example44Family 3) 48 = 64 * Complex.I := by
    rw [setAutoCorr_def]
    have h := block64_setCrossCorr_nonneg _ _ (example44LowCCC 3) (example44LowCCC 3) _ _
      example44Family_block_3 example44Family_block_3 3 0 (by decide) (by decide)
    rw [hhi3, hlow0, hw0, star_zero] at h
    simpa [mul_comm] using h
  have h48_ne : setAutoCorr 4 4 64 (example44Family 3) 48 ≠ -64 := by
    rw [h48]; intro h; have him := congrArg Complex.im h; simp at him
  have h08 : example44Family 3 0 8 = 1 := by
    have h := example44Family_block_3 0 0 8
    have hidx : (⟨(0 : Fin 4).val * 16 + (8 : Fin 16).val, by omega⟩ : Fin 64) = 8 := rfl
    rw [hidx] at h; rw [h, example44LowCCC_eq_explicit]; decide
  have h08_fig : example44Fig1Family 3 0 8 = 1 := by
    have h := example44Fig1Family_block_3 0 0 8
    have hidx : (⟨(0 : Fin 4).val * 16 + (8 : Fin 16).val, by omega⟩ : Fin 64) = 8 := rfl
    rw [hidx] at h; rw [h, example44LowCCC_eq_explicit]; decide
  exact ⟨h16, h16_ne, h48, h48_ne, h08, h08_fig, by decide⟩

/-- Structural characterization and entry-mismatch counts for the displayed $4 \times 64$ matrices
`printedF3` and `printedF10` in Example 4.4 of `cc.tex`: `printedF3` has constant $x_3$-block
offsets $(0, 0, 0, 0)$, `printedF10` has $x_3$-block offsets $(0, 2, 0, 2)$, on the initial block
$0 \le r < 16$ both equal `example44Family` shifted by $+2 \pmod 4$ precisely on $x_2 = 2$
(`qDigit 4 r 1 = 2`), and across all $256$ entries `example44Family` differs in $160$ entries
while `example44Fig1Family` differs in $96$ entries. -/
theorem example_4_4_printed_matrix_mismatch :
    (∀ n i, printedF3 n i = printedF3 n ⟨i.val % 16, by omega⟩) ∧
    (∀ n i, printedF10 n i = printedF10 n ⟨i.val % 16, by omega⟩ +
      2 * ((i.val / 16 : ℕ) : ZMod 4)) ∧
    (∀ n (r : Fin 16),
      printedF3 n ⟨r.val, by omega⟩ =
        example44Family 3 n ⟨r.val, by omega⟩ +
          (if qDigit 4 r.val 1 = 2 then 2 else 0) ∧
      printedF10 n ⟨r.val, by omega⟩ =
        example44Family 10 n ⟨r.val, by omega⟩ +
          (if qDigit 4 r.val 1 = 2 then 2 else 0)) ∧
    ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
      (fun x ↦ example44Family 3 x.1 x.2 ≠ printedF3 x.1 x.2)).card = 160 ∧
    ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
      (fun x ↦ example44Family 10 x.1 x.2 ≠ printedF10 x.1 x.2)).card = 160 ∧
    ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
      (fun x ↦ example44Fig1Family 3 x.1 x.2 ≠ printedF3 x.1 x.2)).card = 96 ∧
    ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
      (fun x ↦ example44Fig1Family 10 x.1 x.2 ≠ printedF10 x.1 x.2)).card = 96 := by
  have hper3 : ∀ n i, printedF3 n i = printedF3 n ⟨i.val % 16, by omega⟩ := by
    intro n i
    rw [printedF3_eq_block16, printedF3_eq_block16]
    simp
  have hper10 : ∀ n i, printedF10 n i = printedF10 n ⟨i.val % 16, by omega⟩ +
      2 * ((i.val / 16 : ℕ) : ZMod 4) := by
    intro n i
    rw [printedF10_eq_block16 n i, printedF10_eq_block16 n ⟨i.val % 16, by omega⟩]
    have hdiv0 : (i.val % 16) / 16 = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
    simp [hdiv0]
  have hblk0 : ∀ n (r : Fin 16),
      printedF3 n ⟨r.val, by omega⟩ =
        example44Family 3 n ⟨r.val, by omega⟩ +
          (if qDigit 4 r.val 1 = 2 then 2 else 0) ∧
      printedF10 n ⟨r.val, by omega⟩ =
        example44Family 10 n ⟨r.val, by omega⟩ +
          (if qDigit 4 r.val 1 = 2 then 2 else 0) := by
    intro n r
    have hr_idx : (⟨r.val, by omega⟩ : Fin 64) =
        ⟨(0 : Fin 4).val * 16 + r.val, by omega⟩ := by ext; simp
    have hmod : (⟨r.val, by omega⟩ : Fin 64).val % 16 = r.val := Nat.mod_eq_of_lt r.isLt
    have hdiv : (⟨r.val, by omega⟩ : Fin 64).val / 16 = 0 := Nat.div_eq_of_lt r.isLt
    have hrmod : (⟨(⟨r.val, by omega⟩ : Fin 64).val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
        r := Fin.ext hmod
    have hdig : (qDigit 4 r.val 1 = 2) ↔ (r.val / 4 = 2) := by
      rw [qDigit_def]
      fin_cases r <;> decide
    constructor
    · rw [printedF3_eq_block16, hrmod, printed_x2_shift_F3, hr_idx,
        example44Family_block_3 n 0 r, show example44High ![2, 0, 3] 0 0 = 0 by decide, add_zero]
      by_cases h2 : r.val / 4 = 2
      · rw [ite_eq_left h2, ite_eq_left (hdig.mpr h2)]
      · rw [ite_eq_right h2, ite_eq_right (mt hdig.mp h2)]
    · rw [printedF10_eq_block16, hrmod, hdiv, printed_x2_shift_F10, hr_idx,
        example44Family_block_10 n 0 r, show example44High ![2, 0, 3] 2 0 = 0 by decide]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      by_cases h2 : r.val / 4 = 2
      · rw [ite_eq_left h2, ite_eq_left (hdig.mpr h2)]
      · rw [ite_eq_right h2, ite_eq_right (mt hdig.mp h2)]
  have hc_lit3 :
      ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
        (fun x ↦ example44Family 3 x.1 x.2 ≠ printedF3 x.1 x.2)).card = 160 := by
    simp_rw [example44Family_eq_eval]
    rw [card_mismatch_eval_eq ![2, 0, 3] 3 printedF3 ![0, 0, 0, 0] printedF3_eq]
    decide
  have hc_lit10 :
      ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
        (fun x ↦ example44Family 10 x.1 x.2 ≠ printedF10 x.1 x.2)).card = 160 := by
    simp_rw [example44Family_eq_eval]
    have hp10 : (⟨(10 : Fin 16).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 := by decide
    have hP10 : ∀ n i, printedF10 n i =
        example44LowCCC ⟨(10 : Fin 16).val % 4, Nat.mod_lt _ (by decide)⟩ n
          ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ +
        (![0, 2, 0, 2] : Fin 4 → ZMod 4) ⟨i.val / 16, by omega⟩ +
        (if ((i.val % 16) / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) := by
      intro n i; rw [hp10]; exact printedF10_eq n i
    rw [card_mismatch_eval_eq ![2, 0, 3] 10 printedF10 ![0, 2, 0, 2] hP10]
    decide
  have hc_fig3 :
      ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
        (fun x ↦ example44Fig1Family 3 x.1 x.2 ≠ printedF3 x.1 x.2)).card = 96 := by
    simp_rw [example44Fig1Family_eq_eval]
    rw [card_mismatch_eval_eq ![2, 1, 1] 3 printedF3 ![0, 0, 0, 0] printedF3_eq]
    decide
  have hc_fig10 :
      ((Finset.univ : Finset (Fin 4 × Fin 64)).filter
        (fun x ↦ example44Fig1Family 10 x.1 x.2 ≠ printedF10 x.1 x.2)).card = 96 := by
    simp_rw [example44Fig1Family_eq_eval]
    have hp10 : (⟨(10 : Fin 16).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 := by decide
    have hP10 : ∀ n i, printedF10 n i =
        example44LowCCC ⟨(10 : Fin 16).val % 4, Nat.mod_lt _ (by decide)⟩ n
          ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ +
        (![0, 2, 0, 2] : Fin 4 → ZMod 4) ⟨i.val / 16, by omega⟩ +
        (if ((i.val % 16) / 4 : ℕ) = 2 then (2 : ZMod 4) else 0) := by
      intro n i; rw [hp10]; exact printedF10_eq n i
    rw [card_mismatch_eval_eq ![2, 1, 1] 10 printedF10 ![0, 2, 0, 2] hP10]
    decide
  exact ⟨hper3, hper10, hblk0, hc_lit3, hc_lit10, hc_fig3, hc_fig10⟩

end Section4Example

end Papers.arxiv_2308_04676
