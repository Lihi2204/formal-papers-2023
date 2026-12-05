module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Decoding

/-!
# Probabilistic Greedy Local Pretreatment Algorithm (`Section 5.3` and `Appendix C`)

This module formalizes Section 5.3 and Appendix C (`main.tex:809–839, 974–1003`) of Zhao, Wu,
and Guo (`arXiv:2303.05267v1`), covering:
- local Pauli weights $(w_x, w_y, w_z) \in \{0, 1, 2, 3, 4\}^3$ attached to each data qubit;
- the exact syndrome-weight update identity $\mathrm{wt}(\sigma') + 2 w_p(d) = \mathrm{wt}(\sigma)
  + 4$ under single-qubit Pauli flips for $\alpha_x, \alpha_y, \alpha_z \ge 2$;
- the state machine `GreedyState` / `GreedyStep` / `GreedyRun` for Steps 2–4 of Appendix C;
- strict termination (well-foundedness of `GreedyStep`) and linear step-count bounds
  ($\le N / 2$ weight-decreasing Steps 2–3, $\le 3 N$ flag-setting Step 4 transitions, and
  $\le 4 N$ total transitions, sharpening the paper's $O(N^3)$ complexity bound to $O(N^2)$);
- the failure characterization when all weights satisfy $w_p(d) \le 1$.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp only [hp, h.mp hp, ite_true]
  · simp only [hp, mt h.mpr hp, ite_false]

/-- Total number of excited stabilizers (Hamming weight of a syndrome `σ`). -/
def syndromeWeight {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (σ : ChamonStabSite αx αy αz → ZMod 2) : ℕ :=
  (Finset.univ.filter fun s => σ s = 1).card

theorem syndromeWeight_eq_zero_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (σ : ChamonStabSite αx αy αz → ZMod 2) :
    syndromeWeight σ = 0 ↔ σ = 0 := by
  constructor
  · intro h
    funext s
    rcases zmod2_cases (σ s) with h0 | h1
    · exact h0
    · exfalso
      have hmem : s ∈ Finset.univ.filter (fun t => σ t = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1⟩
      rw [Finset.card_eq_zero.mp h] at hmem
      exact Finset.notMem_empty s hmem
  · intro h
    simp [syndromeWeight, h]

theorem syndromeWeight_le_card_data {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (σ : ChamonStabSite αx αy αz → ZMod 2) :
    syndromeWeight σ ≤ Fintype.card (ChamonData αx αy αz) := by
  calc syndromeWeight σ ≤ (Finset.univ : Finset (ChamonStabSite αx αy αz)).card :=
        Finset.card_filter_le _ _
    _ = Fintype.card (ChamonStabSite αx αy αz) := Finset.card_univ
    _ = 4 * αx * αy * αz := card_chamonStabSite αx αy αz
    _ = Fintype.card (ChamonData αx αy αz) := (card_chamonData αx αy αz).symm

/-- Adjacent stabilizer site `d + e` for an odd-parity unit step `e`. -/
def adjStab {αx αy αz : ℕ} (d : ChamonData αx αy αz) (e : ChamonSite αx αy αz)
    (he : siteParity e = 1) : ChamonStabSite αx αy αz :=
  ⟨d.1 + e, by rw [map_add, d.2, he, zero_add]⟩

/-- Local $X$-weight $w_x(d) \in \{0, 1, 2, 3, 4\}$ (`Appendix C`, Step 1, `main.tex:977`):
number of excited stabilizers among the four adjacent stabilizers $d \pm e_y, d \pm e_z$ in the
plane perpendicular to the $x$-axis. Note: `main.tex:977` prints $1 \le w_x \le 4$ as a minor typo
for $0 \le w_x \le 4$. -/
def greedyWeightX {αx αy αz : ℕ} (σ : ChamonStabSite αx αy αz → ZMod 2)
    (d : ChamonData αx αy αz) : ℕ :=
  (if σ (adjStab d eyMinus siteParity_eyMinus) = 1 then 1 else 0) +
  (if σ (adjStab d eyPlus siteParity_eyPlus) = 1 then 1 else 0) +
  (if σ (adjStab d ezMinus siteParity_ezMinus) = 1 then 1 else 0) +
  (if σ (adjStab d ezPlus siteParity_ezPlus) = 1 then 1 else 0)

/-- Local $Y$-weight $w_y(d) \in \{0, 1, 2, 3, 4\}$ (`Appendix C`, Step 1, `main.tex:979`):
number of excited stabilizers among $d \pm e_x, d \pm e_z$. -/
def greedyWeightY {αx αy αz : ℕ} (σ : ChamonStabSite αx αy αz → ZMod 2)
    (d : ChamonData αx αy αz) : ℕ :=
  (if σ (adjStab d exMinus siteParity_exMinus) = 1 then 1 else 0) +
  (if σ (adjStab d exPlus siteParity_exPlus) = 1 then 1 else 0) +
  (if σ (adjStab d ezMinus siteParity_ezMinus) = 1 then 1 else 0) +
  (if σ (adjStab d ezPlus siteParity_ezPlus) = 1 then 1 else 0)

/-- Local $Z$-weight $w_z(d) \in \{0, 1, 2, 3, 4\}$ (`Appendix C`, Step 1, `main.tex:979`):
number of excited stabilizers among $d \pm e_x, d \pm e_y$. -/
def greedyWeightZ {αx αy αz : ℕ} (σ : ChamonStabSite αx αy αz → ZMod 2)
    (d : ChamonData αx αy αz) : ℕ :=
  (if σ (adjStab d exMinus siteParity_exMinus) = 1 then 1 else 0) +
  (if σ (adjStab d exPlus siteParity_exPlus) = 1 then 1 else 0) +
  (if σ (adjStab d eyMinus siteParity_eyMinus) = 1 then 1 else 0) +
  (if σ (adjStab d eyPlus siteParity_eyPlus) = 1 then 1 else 0)

/-- Unified greedy weight vector $(w_x, w_y, w_z)$ indexed by `p : Fin 3` (`0 = X`, `1 = Y`,
`2 = Z`). -/
def greedyWeight {αx αy αz : ℕ} (σ : ChamonStabSite αx αy αz → ZMod 2)
    (d : ChamonData αx αy αz) : Fin 3 → ℕ
  | ⟨0, _⟩ => greedyWeightX σ d
  | ⟨1, _⟩ => greedyWeightY σ d
  | ⟨2, _⟩ => greedyWeightZ σ d

theorem greedyWeight_le_four {αx αy αz : ℕ} (σ : ChamonStabSite αx αy αz → ZMod 2)
    (d : ChamonData αx αy αz) (p : Fin 3) : greedyWeight σ d p ≤ 4 := by
  fin_cases p <;> simp only [greedyWeight, greedyWeightX, greedyWeightY, greedyWeightZ] <;>
    split_ifs <;> omega

theorem greedyWeightX_zero {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    greedyWeightX (0 : ChamonStabSite αx αy αz → ZMod 2) d = 0 := by
  simp [greedyWeightX]

/-- Syndrome after applying a single-qubit Pauli flip `p : Fin 3` (`0 = X`, `1 = Y`, `2 = Z`) at
data qubit `d`. -/
def flipSyndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (σ : ChamonStabSite αx αy αz → ZMod 2) (d : ChamonData αx αy αz) :
    Fin 3 → (ChamonStabSite αx αy αz → ZMod 2)
  | ⟨0, _⟩ => σ + chamonSyndrome (siteInd d.1) 0
  | ⟨1, _⟩ => σ + chamonSyndrome (siteInd d.1) (siteInd d.1)
  | ⟨2, _⟩ => σ + chamonSyndrome 0 (siteInd d.1)

private def flipOne {α : Type*} [DecidableEq α] (σ : α → ZMod 2) (s₀ : α) : α → ZMod 2 :=
  fun s => σ s + if s = s₀ then 1 else 0

private lemma syndromeWeight_flipOne {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (σ : ChamonStabSite αx αy αz → ZMod 2) (s₀ : ChamonStabSite αx αy αz) :
    syndromeWeight (flipOne σ s₀) + 2 * (if σ s₀ = 1 then 1 else 0) = syndromeWeight σ + 1 := by
  unfold syndromeWeight
  rcases zmod2_cases (σ s₀) with h0 | h1
  · have hfilt : (Finset.univ.filter fun s => flipOne σ s₀ s = 1) =
        insert s₀ (Finset.univ.filter fun s => σ s = 1) := by
      ext s
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      by_cases hs : s = s₀
      · subst hs; simp [flipOne, h0]
      · simp [flipOne, hs]
    have hnot : s₀ ∉ Finset.univ.filter (fun s => σ s = 1) := by simp [h0]
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    simp [h0]
  · have hfilt : (Finset.univ.filter fun s => flipOne σ s₀ s = 1) =
        (Finset.univ.filter fun s => σ s = 1).erase s₀ := by
      ext s
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
      by_cases hs : s = s₀
      · subst hs
        have h11 : (1 : ZMod 2) + 1 ≠ 1 := by decide
        simp [flipOne, h1, h11]
      · simp [flipOne, hs]
    have hmem : s₀ ∈ Finset.univ.filter (fun s => σ s = 1) := by simp [h1]
    rw [hfilt, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ (Finset.univ.filter fun s => σ s = 1).card := Finset.card_pos.mpr ⟨s₀, hmem⟩
    simp only [h1, ite_true]
    omega

private lemma syndromeWeight_flipFour {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (σ : ChamonStabSite αx αy αz → ZMod 2) (s₁ s₂ s₃ s₄ : ChamonStabSite αx αy αz)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h14 : s₁ ≠ s₄)
    (h23 : s₂ ≠ s₃) (h24 : s₂ ≠ s₄) (h34 : s₃ ≠ s₄) :
    syndromeWeight (fun s => σ s + (if s = s₁ then 1 else 0) + (if s = s₂ then 1 else 0) +
      (if s = s₃ then 1 else 0) + (if s = s₄ then 1 else 0)) +
      2 * ((if σ s₁ = 1 then 1 else 0) + (if σ s₂ = 1 then 1 else 0) +
        (if σ s₃ = 1 then 1 else 0) + (if σ s₄ = 1 then 1 else 0)) =
      syndromeWeight σ + 4 := by
  let σ₁ := flipOne σ s₁
  let σ₂ := flipOne σ₁ s₂
  let σ₃ := flipOne σ₂ s₃
  let σ₄ := flipOne σ₃ s₄
  have h4 : syndromeWeight σ₄ + 2 * (if σ₃ s₄ = 1 then 1 else 0) = syndromeWeight σ₃ + 1 :=
    syndromeWeight_flipOne σ₃ s₄
  have h3 : syndromeWeight σ₃ + 2 * (if σ₂ s₃ = 1 then 1 else 0) = syndromeWeight σ₂ + 1 :=
    syndromeWeight_flipOne σ₂ s₃
  have h2 : syndromeWeight σ₂ + 2 * (if σ₁ s₂ = 1 then 1 else 0) = syndromeWeight σ₁ + 1 :=
    syndromeWeight_flipOne σ₁ s₂
  have h1 : syndromeWeight σ₁ + 2 * (if σ s₁ = 1 then 1 else 0) = syndromeWeight σ + 1 :=
    syndromeWeight_flipOne σ s₁
  have hv2 : σ₁ s₂ = σ s₂ := by simp [σ₁, flipOne, Ne.symm h12]
  have hv3 : σ₂ s₃ = σ s₃ := by simp [σ₂, σ₁, flipOne, Ne.symm h13, Ne.symm h23]
  have hv4 : σ₃ s₄ = σ s₄ := by simp [σ₃, σ₂, σ₁, flipOne, Ne.symm h14, Ne.symm h24, Ne.symm h34]
  have heq : (fun s => σ s + (if s = s₁ then 1 else 0) + (if s = s₂ then 1 else 0) +
      (if s = s₃ then 1 else 0) + (if s = s₄ then 1 else 0)) = σ₄ := by
    funext s; simp only [σ₄, σ₃, σ₂, σ₁, flipOne]
  rw [heq]
  rw [hv2] at h2; rw [hv3] at h3; rw [hv4] at h4
  omega

private lemma neg_one_ne_one_zmod_two_mul {m : ℕ} (hm : 2 ≤ m) :
    (-1 : ZMod (2 * m)) ≠ (1 : ZMod (2 * m)) := by
  intro h
  have h2 : (2 : ZMod (2 * m)) = 0 := by linear_combination -h
  have hdvd : 2 * m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * m)).mp (by simpa using h2)
  have hle : 2 * m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma one_ne_zero_zmod_two_mul {m : ℕ} [NeZero m] :
    (1 : ZMod (2 * m)) ≠ (0 : ZMod (2 * m)) := by
  intro h
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hdvd : 2 * m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (2 * m)).mp (by simpa using h)
  have hle : 2 * m ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **Exact syndrome-weight change under a single-qubit Pauli flip (`Appendix C`,
`main.tex:980–994`)**: for $\alpha_x, \alpha_y, \alpha_z \ge 2$ (so all four adjacent stabilizers
are distinct), flipping Pauli $P_d$ ($p \in \{X, Y, Z\}$) satisfies
$\mathrm{wt}(\sigma') + 2 w_p(d) = \mathrm{wt}(\sigma) + 4$.
In particular, $w_p = 4$ decreases $\mathrm{wt}(\sigma)$ by $4$, $w_p = 3$ decreases it by $2$,
and $w_p = 2$ preserves it. -/
theorem syndromeWeight_flipSyndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz)
    (σ : ChamonStabSite αx αy αz → ZMod 2) (d : ChamonData αx αy αz) (p : Fin 3) :
    syndromeWeight (flipSyndrome σ d p) + 2 * greedyWeight σ d p = syndromeWeight σ + 4 := by
  have hxne : (-1 : ZMod (2 * αx)) ≠ 1 := neg_one_ne_one_zmod_two_mul hx
  have hyne : (-1 : ZMod (2 * αy)) ≠ 1 := neg_one_ne_one_zmod_two_mul hy
  have hzne : (-1 : ZMod (2 * αz)) ≠ 1 := neg_one_ne_one_zmod_two_mul hz
  have hx10 : (1 : ZMod (2 * αx)) ≠ 0 := one_ne_zero_zmod_two_mul
  have hy10 : (1 : ZMod (2 * αy)) ≠ 0 := one_ne_zero_zmod_two_mul
  have hz10 : (1 : ZMod (2 * αz)) ≠ 0 := one_ne_zero_zmod_two_mul
  have hxm0 : (-1 : ZMod (2 * αx)) ≠ 0 := neg_ne_zero.mpr hx10
  have hym0 : (-1 : ZMod (2 * αy)) ≠ 0 := neg_ne_zero.mpr hy10
  have hzm0 : (-1 : ZMod (2 * αz)) ≠ 0 := neg_ne_zero.mpr hz10
  have hite : ∀ (e : ChamonSite αx αy αz) (he : siteParity e = 1) (s : ChamonStabSite αx αy αz),
      (if s.1 = d.1 + e then (1 : ZMod 2) else 0) = if s = adjStab d e he then 1 else 0 :=
    fun e he s => ite_zmod2_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  fin_cases p <;> dsimp only
  · have hfn : flipSyndrome σ d ⟨0, by decide⟩ = fun s =>
        σ s + (if s = adjStab d eyMinus siteParity_eyMinus then 1 else 0) +
        (if s = adjStab d eyPlus siteParity_eyPlus then 1 else 0) +
        (if s = adjStab d ezMinus siteParity_ezMinus then 1 else 0) +
        (if s = adjStab d ezPlus siteParity_ezPlus then 1 else 0) := by
      funext s
      simp only [flipSyndrome, Pi.add_apply, chamonSyndrome_singleX d.1 d.2 s,
        hite _ siteParity_eyMinus, hite _ siteParity_eyPlus,
        hite _ siteParity_ezMinus, hite _ siteParity_ezPlus]
      ring
    rw [hfn]
    refine syndromeWeight_flipFour σ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro h <;>
      have h1 := congrArg (fun s : ChamonStabSite αx αy αz => s.1) h <;>
      simp only [adjStab, eyMinus_def, eyPlus_def, ezMinus_def, ezPlus_def] at h1
    · exact hyne (add_left_cancel (congrArg (fun q => q.2.1) h1))
    · exact hym0 (by simpa using congrArg (fun q => q.2.1) h1)
    · exact hym0 (by simpa using congrArg (fun q => q.2.1) h1)
    · exact hy10 (by simpa using congrArg (fun q => q.2.1) h1)
    · exact hy10 (by simpa using congrArg (fun q => q.2.1) h1)
    · exact hzne (add_left_cancel (congrArg (fun q => q.2.2) h1))
  · have hfn : flipSyndrome σ d ⟨1, by decide⟩ = fun s =>
        σ s + (if s = adjStab d exMinus siteParity_exMinus then 1 else 0) +
        (if s = adjStab d exPlus siteParity_exPlus then 1 else 0) +
        (if s = adjStab d ezMinus siteParity_ezMinus then 1 else 0) +
        (if s = adjStab d ezPlus siteParity_ezPlus then 1 else 0) := by
      funext s
      simp only [flipSyndrome, Pi.add_apply, chamonSyndrome_singleY d.1 d.2 s,
        hite _ siteParity_exMinus, hite _ siteParity_exPlus,
        hite _ siteParity_ezMinus, hite _ siteParity_ezPlus]
      ring
    rw [hfn]
    refine syndromeWeight_flipFour σ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro h <;>
      have h1 := congrArg (fun s : ChamonStabSite αx αy αz => s.1) h <;>
      simp only [adjStab, exMinus_def, exPlus_def, ezMinus_def, ezPlus_def] at h1
    · exact hxne (add_left_cancel (congrArg Prod.fst h1))
    · exact hxm0 (by simpa using congrArg Prod.fst h1)
    · exact hxm0 (by simpa using congrArg Prod.fst h1)
    · exact hx10 (by simpa using congrArg Prod.fst h1)
    · exact hx10 (by simpa using congrArg Prod.fst h1)
    · exact hzne (add_left_cancel (congrArg (fun q => q.2.2) h1))
  · have hfn : flipSyndrome σ d ⟨2, by decide⟩ = fun s =>
        σ s + (if s = adjStab d exMinus siteParity_exMinus then 1 else 0) +
        (if s = adjStab d exPlus siteParity_exPlus then 1 else 0) +
        (if s = adjStab d eyMinus siteParity_eyMinus then 1 else 0) +
        (if s = adjStab d eyPlus siteParity_eyPlus then 1 else 0) := by
      funext s
      simp only [flipSyndrome, Pi.add_apply, chamonSyndrome_singleZ d.1 d.2 s,
        hite _ siteParity_exMinus, hite _ siteParity_exPlus,
        hite _ siteParity_eyMinus, hite _ siteParity_eyPlus]
      ring
    rw [hfn]
    refine syndromeWeight_flipFour σ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro h <;>
      have h1 := congrArg (fun s : ChamonStabSite αx αy αz => s.1) h <;>
      simp only [adjStab, exMinus_def, exPlus_def, eyMinus_def, eyPlus_def] at h1
    · exact hxne (add_left_cancel (congrArg Prod.fst h1))
    · exact hxm0 (by simpa using congrArg Prod.fst h1)
    · exact hxm0 (by simpa using congrArg Prod.fst h1)
    · exact hx10 (by simpa using congrArg Prod.fst h1)
    · exact hx10 (by simpa using congrArg Prod.fst h1)
    · exact hyne (add_left_cancel (congrArg (fun q => q.2.1) h1))

/-- State of the probabilistic greedy local algorithm (`Appendix C`, `main.tex:976–995`):
current syndrome `σ` together with the auxiliary per-qubit flag table `v : d ↦ (v_x, v_y, v_z)`.
-/
structure GreedyState (αx αy αz : ℕ) where
  /-- Current stabilizer syndrome. -/
  σ : ChamonStabSite αx αy αz → ZMod 2
  /-- Auxiliary visited flags `v_p(d)` recording whether Step 4 has already flipped `(d, p)`. -/
  v : ChamonData αx αy αz → Fin 3 → Bool

/-- Number of `(d, p)` entries whose auxiliary Step-4 flag `v_p(d)` is set to `true`. -/
def flagCount {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (v : ChamonData αx αy αz → Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter fun x : ChamonData αx αy αz × Fin 3 => v x.1 x.2 = true).card

theorem flagCount_le {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (v : ChamonData αx αy αz → Fin 3 → Bool) :
    flagCount v ≤ 3 * Fintype.card (ChamonData αx αy αz) := by
  calc flagCount v ≤ (Finset.univ : Finset (ChamonData αx αy αz × Fin 3)).card :=
        Finset.card_filter_le _ _
    _ = Fintype.card (ChamonData αx αy αz × Fin 3) := Finset.card_univ
    _ = Fintype.card (ChamonData αx αy αz) * 3 := by simp [Fintype.card_prod]
    _ = 3 * Fintype.card (ChamonData αx αy αz) := Nat.mul_comm _ _

private lemma flagCount_set_true {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (v : ChamonData αx αy αz → Fin 3 → Bool) (d : ChamonData αx αy αz) (p : Fin 3)
    (hv : v d p = false) :
    flagCount (fun d' p' => if d' = d ∧ p' = p then true else v d' p') = flagCount v + 1 := by
  unfold flagCount
  have hfilt : (Finset.univ.filter fun x : ChamonData αx αy αz × Fin 3 =>
      (if x.1 = d ∧ x.2 = p then true else v x.1 x.2) = true) =
      insert (d, p) (Finset.univ.filter fun x => v x.1 x.2 = true) := by
    ext ⟨d', p'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
    by_cases h : d' = d ∧ p' = p
    · simp [h]
    · simp [h]
  have hnot : (d, p) ∉ Finset.univ.filter (fun x : ChamonData αx αy αz × Fin 3 =>
      v x.1 x.2 = true) := by
    simp [hv]
  rw [hfilt, Finset.card_insert_of_notMem hnot]

/-- One transition of the probabilistic greedy local algorithm (`Appendix C`, Steps 2–4,
`main.tex:980–995`). -/
inductive GreedyStep {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    GreedyState αx αy αz → GreedyState αx αy αz → Prop
  /-- Step 2 (`main.tex:980–985`): flip `(d, p)` when $w_p(d) = 4$. -/
  | step2 {st : GreedyState αx αy αz} (d : ChamonData αx αy αz) (p : Fin 3)
      (hw : greedyWeight st.σ d p = 4) :
      GreedyStep st ⟨flipSyndrome st.σ d p, st.v⟩
  /-- Step 3 (`main.tex:986–990`): when all weights are $< 4$, flip `(d, p)` with $w_p(d) = 3$. -/
  | step3 {st : GreedyState αx αy αz} (d : ChamonData αx αy αz) (p : Fin 3)
      (hlt4 : ∀ d' p', greedyWeight st.σ d' p' < 4)
      (hw : greedyWeight st.σ d p = 3) :
      GreedyStep st ⟨flipSyndrome st.σ d p, st.v⟩
  /-- Step 4 (`main.tex:991–994`): when all weights are $< 3$, flip `(d, p)` with $w_p(d) = 2$
  and $v_p(d) = 0$, setting $v_p(d) := 1$. -/
  | step4 {st : GreedyState αx αy αz} (d : ChamonData αx αy αz) (p : Fin 3)
      (hlt3 : ∀ d' p', greedyWeight st.σ d' p' < 3)
      (hw : greedyWeight st.σ d p = 2)
      (hv : st.v d p = false) :
      GreedyStep st
        ⟨flipSyndrome st.σ d p, fun d' p' => if d' = d ∧ p' = p then true else st.v d' p'⟩

/-- Multi-step execution of `GreedyStep` recording the exact counts `n23` of weight-decreasing
Steps 2–3 and `n4` of flag-setting Step 4 transitions. -/
inductive GreedyRun {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    ℕ → ℕ → GreedyState αx αy αz → GreedyState αx αy αz → Prop
  | refl (st : GreedyState αx αy αz) : GreedyRun 0 0 st st
  | step2 {n23 n4 : ℕ} {st₁ st₂ : GreedyState αx αy αz}
      (d : ChamonData αx αy αz) (p : Fin 3) (hw : greedyWeight st₁.σ d p = 4)
      (hrest : GreedyRun n23 n4 ⟨flipSyndrome st₁.σ d p, st₁.v⟩ st₂) :
      GreedyRun (n23 + 1) n4 st₁ st₂
  | step3 {n23 n4 : ℕ} {st₁ st₂ : GreedyState αx αy αz}
      (d : ChamonData αx αy αz) (p : Fin 3)
      (hlt4 : ∀ d' p', greedyWeight st₁.σ d' p' < 4) (hw : greedyWeight st₁.σ d p = 3)
      (hrest : GreedyRun n23 n4 ⟨flipSyndrome st₁.σ d p, st₁.v⟩ st₂) :
      GreedyRun (n23 + 1) n4 st₁ st₂
  | step4 {n23 n4 : ℕ} {st₁ st₂ : GreedyState αx αy αz}
      (d : ChamonData αx αy αz) (p : Fin 3)
      (hlt3 : ∀ d' p', greedyWeight st₁.σ d' p' < 3) (hw : greedyWeight st₁.σ d p = 2)
      (hv : st₁.v d p = false)
      (hrest : GreedyRun n23 n4
        ⟨flipSyndrome st₁.σ d p, fun d' p' => if d' = d ∧ p' = p then true else st₁.v d' p'⟩
        st₂) :
      GreedyRun n23 (n4 + 1) st₁ st₂

/-- Termination potential `syndromeWeight st.σ / 2 + (3 * N - flagCount st.v)`. -/
def greedyPotential {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (st : GreedyState αx αy αz) : ℕ :=
  syndromeWeight st.σ / 2 + (3 * Fintype.card (ChamonData αx αy αz) - flagCount st.v)

/-- Every `GreedyStep` strictly decreases `greedyPotential`. -/
theorem greedyPotential_lt_of_step {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz)
    {st st' : GreedyState αx αy αz} (hstep : GreedyStep st st') :
    greedyPotential st' < greedyPotential st := by
  cases hstep with
  | step2 d p hw =>
    have hfl := syndromeWeight_flipSyndrome hx hy hz st.σ d p
    rw [hw] at hfl
    simp only [greedyPotential]; omega
  | step3 d p _ hw =>
    have hfl := syndromeWeight_flipSyndrome hx hy hz st.σ d p
    rw [hw] at hfl
    simp only [greedyPotential]; omega
  | step4 d p _ hw hv =>
    have hfl := syndromeWeight_flipSyndrome hx hy hz st.σ d p
    rw [hw] at hfl
    have hfc := flagCount_set_true st.v d p hv
    have hle := flagCount_le (fun d' p' => if d' = d ∧ p' = p then true else st.v d' p')
    simp only [greedyPotential] at *
    omega

/-- **Strict termination of the probabilistic greedy local algorithm (`Appendix C`,
`main.tex:1001`)**: `GreedyStep` is well-founded (no infinite loop can occur). -/
theorem greedyStep_wellFounded {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) :
    WellFounded (fun st' st : GreedyState αx αy αz => GreedyStep st st') :=
  Subrelation.wf (fun h => greedyPotential_lt_of_step hx hy hz h)
    (InvImage.wf greedyPotential wellFounded_lt)

/-- **Step-count complexity bound (`Appendix C`, `main.tex:1001–1002`)**: across any execution
trace of the probabilistic greedy local algorithm on $N = 4\alpha_x\alpha_y\alpha_z$ data qubits
($\alpha_x, \alpha_y, \alpha_z \ge 2$), Steps 2–3 execute at most $\mathrm{wt}(\sigma_0) / 2 \le
N / 2 \le 2 N$ times, Step 4 executes at most $3 N$ times, and the total number of transitions is
at most $4 N \le 5 N$ (yielding $O(N^2)$ work at $O(N)$ per scan, sharpening the paper's $O(N^3)$
estimate). -/
theorem greedyRun_step_bounds {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz)
    {n23 n4 : ℕ} {st₀ st₁ : GreedyState αx αy αz}
    (hrun : GreedyRun n23 n4 st₀ st₁) :
    n23 ≤ Fintype.card (ChamonData αx αy αz) / 2 ∧
    n4 ≤ 3 * Fintype.card (ChamonData αx αy αz) ∧
    n23 + n4 ≤ 4 * Fintype.card (ChamonData αx αy αz) := by
  have hinv : 2 * n23 + syndromeWeight st₁.σ ≤ syndromeWeight st₀.σ ∧
      n4 + flagCount st₀.v = flagCount st₁.v := by
    induction hrun with
    | refl _ => exact ⟨by simp, zero_add _⟩
    | @step2 _ _ st₁' _ d p hw _ ih =>
      dsimp only at ih
      have hfl := syndromeWeight_flipSyndrome hx hy hz st₁'.σ d p
      rw [hw] at hfl
      exact ⟨by omega, ih.2⟩
    | @step3 _ _ st₁' _ d p _ hw _ ih =>
      dsimp only at ih
      have hfl := syndromeWeight_flipSyndrome hx hy hz st₁'.σ d p
      rw [hw] at hfl
      exact ⟨by omega, ih.2⟩
    | @step4 _ _ st₁' _ d p _ hw hv _ ih =>
      dsimp only at ih
      have hfl := syndromeWeight_flipSyndrome hx hy hz st₁'.σ d p
      rw [hw] at hfl
      have hfc := flagCount_set_true st₁'.v d p hv
      exact ⟨by omega, by omega⟩
  have hw0 := syndromeWeight_le_card_data st₀.σ
  have hf1 := flagCount_le st₁.v
  omega

/-- **Failure characterization (`Appendix C`, `main.tex:997–998`)**: if every data qubit has
weights $w_p(d) \le 1$ for all $p \in \{X, Y, Z\}$ (note `main.tex:998` prints $v_p \le 1$ as a
typo for $w_p \le 1$), then no `GreedyStep` transition is enabled; in particular, if $\sigma \ne 0$
the greedy local algorithm fails to eliminate the syndrome. -/
theorem greedyStep_stuck_of_weights_le_one {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (st : GreedyState αx αy αz) (hle : ∀ d p, greedyWeight st.σ d p ≤ 1) :
    ¬ ∃ st', GreedyStep st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | step2 d p hw => have := hle d p; omega
  | step3 d p _ hw => have := hle d p; omega
  | step4 d p _ hw _ => have := hle d p; omega

end

end Papers.arxiv_2303_05267
