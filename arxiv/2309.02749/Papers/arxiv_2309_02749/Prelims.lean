module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RE
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for `arXiv:2309.02749`

Asymptotic notation (`IsBigO`, `IsBigOmega`, `IsLittleO`) following Section 2 of
Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models Defining
Non-Regular Languages"* (`arXiv:2309.02749`, `main.tex:111-153`), together with shared
regular-language closure, non-regularity witnesses, and primitive-recursive graph reachability
utilities built on `Mathlib` and `Cslib`.

## Main definitions

* `Papers.arxiv_2309_02749.IsBigO`: `f(n) ∈ O(g(n))` (`main.tex:150`).
* `Papers.arxiv_2309_02749.IsBigOmega`: `f(n) ∈ Ω(g(n))` (`main.tex:151`, Balcázar convention).
* `Papers.arxiv_2309_02749.IsLittleO`: `f(n) ∈ o(g(n))` (`main.tex:152`).
* `Papers.arxiv_2309_02749.langAnBn`: `{a^n b^n | n ≥ 1}` over `Bool`.
* `Papers.arxiv_2309_02749.langEqualAB`: `{w ∈ {a, b}^* | |w|_a = |w|_b ≥ 1}` over `Bool`.
* `Papers.arxiv_2309_02749.listReachable`: bounded graph reachability for `Primrec` decidability.

## Main results

* `isBigOmega_iff_limsup_pos`: equivalence of `IsBigOmega` with `0 < limsup f(n)/g(n)` in `ℝ≥0∞`.
* `not_isRegular_langAnBn`, `not_isRegular_langEqualAB`: pumping-lemma non-regularity proofs.
* `isRegular_of_finite`, `isRegular_of_nfa`, `isRegular_of_εNFA`: regular-language constructors.
* `primrec_listReachable`, `mem_listReachable_bound`: primitive-recursive reachability completeness.
-/

public section

namespace Papers.arxiv_2309_02749

open Filter

/-! ### Asymptotic notation (Section 2, `main.tex:150-152`) -/

/-- Big-O asymptotic domination on `ℕ → ℕ` (`main.tex:150`):
`f ∈ O(g)` iff there exist `c > 0` and `n₀ ≥ 1` such that `f n ≤ c * g n` for all `n ≥ n₀`. -/
def IsBigO (f g : ℕ → ℕ) : Prop :=
  ∃ c > 0, ∃ n₀ ≥ 1, ∀ n ≥ n₀, f n ≤ c * g n

/-- Characterization of `IsBigO`. -/
theorem isBigO_iff {f g : ℕ → ℕ} :
    IsBigO f g ↔ ∃ c > 0, ∃ n₀ ≥ 1, ∀ n ≥ n₀, f n ≤ c * g n := Iff.rfl

/-- Big-Omega asymptotic lower bound in the Balcázar convention (`main.tex:151`):
`f ∈ Ω(g)` iff `limsup_{n → ∞} f(n) / g(n) > 0`, equivalently there exists `c > 0` such that
for infinitely many `n`, `0 < g n` and `g n ≤ c * f n`. -/
def IsBigOmega (f g : ℕ → ℕ) : Prop :=
  ∃ c > 0, ∀ N, ∃ n ≥ N, 0 < g n ∧ g n ≤ c * f n

/-- Characterization of `IsBigOmega`. -/
theorem isBigOmega_iff {f g : ℕ → ℕ} :
    IsBigOmega f g ↔ ∃ c > 0, ∀ N, ∃ n ≥ N, 0 < g n ∧ g n ≤ c * f n := Iff.rfl

/-- Little-o asymptotic domination (`main.tex:152`):
`f ∈ o(g)` iff for every `c > 0`, eventually `0 < g n` and `c * f n ≤ g n`. -/
def IsLittleO (f g : ℕ → ℕ) : Prop :=
  ∀ c > 0, ∃ n₀ ≥ 1, ∀ n ≥ n₀, 0 < g n ∧ c * f n ≤ g n

/-- Characterization of `IsLittleO`. -/
theorem isLittleO_iff {f g : ℕ → ℕ} :
    IsLittleO f g ↔ ∀ c > 0, ∃ n₀ ≥ 1, ∀ n ≥ n₀, 0 < g n ∧ c * f n ≤ g n := Iff.rfl

theorem isBigO_refl (f : ℕ → ℕ) : IsBigO f f :=
  ⟨1, Nat.one_pos, 1, le_rfl, fun n _ ↦ by simp⟩

theorem IsBigO.trans {f g h : ℕ → ℕ} (hfg : IsBigO f g) (hgh : IsBigO g h) : IsBigO f h := by
  rcases hfg with ⟨c₁, hc₁, n₁, hn₁, h₁⟩
  rcases hgh with ⟨c₂, hc₂, n₂, hn₂, h₂⟩
  refine ⟨c₁ * c₂, Nat.mul_pos hc₁ hc₂, max n₁ n₂, le_trans hn₁ (le_max_left _ _), fun n hn ↦ ?_⟩
  have hfn := h₁ n (le_trans (le_max_left _ _) hn)
  have hgn := h₂ n (le_trans (le_max_right _ _) hn)
  calc
    f n ≤ c₁ * g n := hfn
    _ ≤ c₁ * (c₂ * h n) := Nat.mul_le_mul_left c₁ hgn
    _ = (c₁ * c₂) * h n := (Nat.mul_assoc c₁ c₂ (h n)).symm

theorem IsBigO.of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) : IsBigO f g :=
  ⟨1, Nat.one_pos, 1, le_rfl, fun n _ ↦ by simpa using h n⟩

theorem IsBigO.of_eventually_le {f g : ℕ → ℕ} {c n₀ : ℕ} (hc : 0 < c)
    (h : ∀ n ≥ n₀, f n ≤ c * g n) : IsBigO f g :=
  ⟨c, hc, max n₀ 1, le_max_right _ _, fun n hn ↦ h n (le_trans (le_max_left _ _) hn)⟩

theorem IsBigO.add_const_of_pos {f g : ℕ → ℕ} {c d n₀ : ℕ}
    (h : ∀ n ≥ n₀, f n ≤ c * g n + d) (hg : ∀ n ≥ n₀, 1 ≤ g n) : IsBigO f g := by
  refine ⟨c + d + 1, by omega, max n₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn' : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hf := h n hn'
  have hg1 := hg n hn'
  have hd : d ≤ d * g n := Nat.le_mul_of_pos_right d hg1
  nlinarith

theorem isBigO_const_one_iff {f : ℕ → ℕ} :
    IsBigO f (fun _ ↦ 1) ↔ ∃ C, ∀ n, f n ≤ C := by
  constructor
  · rintro ⟨c, _, n₀, _, h⟩
    let s : Finset ℕ := Finset.range n₀
    refine ⟨max c (s.sup f), fun n ↦ ?_⟩
    by_cases hn : n < n₀
    · exact le_trans (Finset.le_sup (f := f) (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have hle := h n (Nat.le_of_not_lt hn)
      simp only [mul_one] at hle
      exact le_trans hle (le_max_left _ _)
  · rintro ⟨C, hC⟩
    exact ⟨C + 1, Nat.succ_pos C, 1, le_rfl, fun n _ ↦ by simpa using Nat.le_succ_of_le (hC n)⟩

theorem IsBigOmega.mono_left {f f' g : ℕ → ℕ} (hf : IsBigOmega f g) (h : IsBigO f f') :
    IsBigOmega f' g := by
  rcases hf with ⟨c₁, hc₁, h₁⟩
  rcases h with ⟨c₂, hc₂, n₀, _, h₂⟩
  refine ⟨c₁ * c₂, Nat.mul_pos hc₁ hc₂, fun N ↦ ?_⟩
  rcases h₁ (max N n₀) with ⟨n, hn, hgn, hle⟩
  refine ⟨n, le_trans (le_max_left _ _) hn, hgn, ?_⟩
  have hff' := h₂ n (le_trans (le_max_right _ _) hn)
  calc
    g n ≤ c₁ * f n := hle
    _ ≤ c₁ * (c₂ * f' n) := Nat.mul_le_mul_left c₁ hff'
    _ = (c₁ * c₂) * f' n := (Nat.mul_assoc c₁ c₂ (f' n)).symm

theorem IsBigOmega.not_isBigO_one {f : ℕ → ℕ} (hf : IsBigOmega f id) :
    ¬ IsBigO f (fun _ ↦ 1) := by
  rw [isBigO_const_one_iff]
  rintro ⟨C, hC⟩
  rcases hf with ⟨c, _, h⟩
  rcases h (c * C + 1) with ⟨n, hn, _, hle⟩
  have hfn := hC n
  have hmul : c * f n ≤ c * C := Nat.mul_le_mul_left c hfn
  simp only [id_eq] at hle
  omega

/-- For any eventually positive `g`, `IsBigOmega f g` is equivalent to the `ℝ≥0∞`-valued
`limsup_{n → ∞} (f n / g n) > 0` formulation in `main.tex:151`. -/
theorem isBigOmega_iff_limsup_pos {f g : ℕ → ℕ} (hg : ∃ N₀, ∀ n ≥ N₀, 0 < g n) :
    IsBigOmega f g ↔
      (0 : ENNReal) < Filter.limsup (fun n ↦ (f n : ENNReal) / (g n : ENNReal)) atTop := by
  rcases hg with ⟨N₀, hN₀⟩
  constructor
  · rintro ⟨c, hc, h⟩
    have hc_ne : (c : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
    have hpos : (0 : ENNReal) < (c : ENNReal)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top c)
    refine lt_of_lt_of_le hpos ?_
    refine le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro N
    rcases h (max N N₀) with ⟨n, hn, hgn, hle⟩
    refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
    have hgn_ne : (g n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgn)
    have hgn_top : (g n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (g n)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hgn_ne) (Or.inl hgn_top)]
    have hcast : (g n : ENNReal) ≤ (c : ENNReal) * (f n : ENNReal) := by
      exact_mod_cast hle
    calc
      (c : ENNReal)⁻¹ * (g n : ENNReal)
          ≤ (c : ENNReal)⁻¹ * ((c : ENNReal) * (f n : ENNReal)) :=
            mul_le_mul_right hcast (c : ENNReal)⁻¹
      _ = ((c : ENNReal)⁻¹ * (c : ENNReal)) * (f n : ENNReal) := by rw [mul_assoc]
      _ = (f n : ENNReal) := by
            rw [ENNReal.inv_mul_cancel hc_ne (ENNReal.natCast_ne_top c), one_mul]
  · intro hlim
    obtain ⟨r, hr0, hr_lt⟩ := exists_between hlim
    obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℕ, 0 < c ∧ (c : ENNReal)⁻¹ ≤ r := by
      cases r with
      | top => exact ⟨1, Nat.one_pos, le_top⟩
      | coe x =>
        have hx : (0 : NNReal) < x := ENNReal.coe_pos.mp hr0
        obtain ⟨c, hc⟩ := exists_nat_gt (x⁻¹ : NNReal)
        have hc_pos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · exfalso
            simp only [Nat.cast_zero] at hc
            exact not_lt_of_ge (zero_le (a := (x⁻¹ : NNReal))) hc
          · exact hpos
        refine ⟨c, hc_pos, ?_⟩
        have hc_nn : (c : NNReal)⁻¹ ≤ x := by
          rw [← inv_inv x]
          exact inv_anti₀ (inv_pos.mpr hx) (le_of_lt hc)
        have hc_cast : ((c : ENNReal)⁻¹) = (((c : NNReal)⁻¹ : NNReal) : ENNReal) := by
          rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos))]
          simp
        rw [hc_cast]
        exact ENNReal.coe_le_coe.mpr hc_nn
    have hfreq : ∃ᶠ n in atTop, r < (f n : ENNReal) / (g n : ENNReal) :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hr_lt
    rw [Filter.frequently_atTop] at hfreq
    refine ⟨c, hc_pos, fun N ↦ ?_⟩
    rcases hfreq (max N N₀) with ⟨n, hn, hnr⟩
    have hgn : 0 < g n := hN₀ n (le_trans (le_max_right _ _) hn)
    have hgn_ne : (g n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgn)
    have hgn_top : (g n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (g n)
    have hinv_le : (c : ENNReal)⁻¹ ≤ (f n : ENNReal) / (g n : ENNReal) :=
      le_trans hc_le (le_of_lt hnr)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hgn_ne) (Or.inl hgn_top)] at hinv_le
    have hmul : (g n : ENNReal) ≤ (c : ENNReal) * (f n : ENNReal) := by
      have := mul_le_mul_right hinv_le (c : ENNReal)
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos))
        (ENNReal.natCast_ne_top c), one_mul] at this
      exact this
    exact ⟨n, le_trans (le_max_left _ _) hn, hgn, by exact_mod_cast hmul⟩

theorem not_isBigOmega_iff_isLittleO {f g : ℕ → ℕ} (hg : ∃ N₀, ∀ n ≥ N₀, 0 < g n) :
    ¬ IsBigOmega f g ↔ IsLittleO f g := by
  rcases hg with ⟨N₀, hN₀⟩
  constructor
  · intro hnot c hc
    by_contra h
    push Not at h
    apply hnot
    refine ⟨c, hc, fun N ↦ ?_⟩
    have hge1 : 1 ≤ max (max N N₀) 1 := le_max_right _ _
    rcases h (max (max N N₀) 1) hge1 with ⟨n, hn, hbad⟩
    have hn_N : N ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn_N0 : N₀ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hgn : 0 < g n := hN₀ n hn_N0
    have hlt := hbad hgn
    exact ⟨n, hn_N, hgn, le_of_lt hlt⟩
  · intro hlo ⟨c, hc, h⟩
    rcases hlo (c + 1) (Nat.succ_pos c) with ⟨n₀, _, h₀⟩
    rcases h n₀ with ⟨n, hn, _, hle⟩
    rcases h₀ n hn with ⟨_, hcf⟩
    have h1 : c * f n + f n ≤ g n := by
      simpa [Nat.succ_mul] using hcf
    rcases Nat.eq_zero_or_pos (f n) with hf0 | hfpos
    · rw [hf0, mul_zero] at hle
      have hgn : 0 < g n := (h₀ n hn).1
      omega
    · omega

/-! ### Regular-language helpers and classic non-regular witnesses -/

/-- Every finite language over any alphabet is regular. -/
theorem isRegular_of_finite {α : Type*} {L : Language α} (hL : Set.Finite (L : Set (List α))) :
    L.IsRegular := by
  classical
  have hsingle : ∀ w : List α, ({w} : Language α).IsRegular := by
    intro w
    induction w with
    | nil => exact Cslib.Language.IsRegular.one
    | cons a ws ih =>
      have heq : ({a :: ws} : Language α) = ({[a]} : Language α) * ({ws} : Language α) := by
        ext u
        simp only [Language.mem_mul]
        constructor
        · rintro rfl; exact ⟨[a], rfl, ws, rfl, rfl⟩
        · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
      rw [heq]
      exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a) ih
  have hlang : L = ⨆ w : hL.toFinset, ({w.1} : Language α) := by
    ext w
    simp only [Language.mem_iSup]
    constructor
    · intro hw
      exact ⟨⟨w, hL.mem_toFinset.mpr hw⟩, rfl⟩
    · rintro ⟨⟨u, hu⟩, rfl⟩
      exact hL.mem_toFinset.mp hu
  rw [hlang]
  have hi : (⨆ w : hL.toFinset, ({w.1} : Language α)) =
      ⨆ (w : hL.toFinset) (_ : w ∈ (Set.univ : Set hL.toFinset)), ({w.1} : Language α) := by
    ext x; simp
  rw [hi]
  exact Cslib.Language.IsRegular.iSup (fun w _ ↦ hsingle w.1)

/-- Adding or removing the empty word preserves regularity. -/
theorem isRegular_insert_nil_iff {α : Type*} {L : Language α} :
    (L + (1 : Language α)).IsRegular ↔ L.IsRegular ∨ (L \ (1 : Language α)).IsRegular := by
  constructor
  · intro h
    right
    have hdiff : L \ (1 : Language α) = (L + (1 : Language α)) ⊓ ((1 : Language α)ᶜ) := by
      ext w
      change w ∈ L ∧ w ∉ (1 : Language α) ↔
        (w ∈ L ∨ w ∈ (1 : Language α)) ∧ w ∉ (1 : Language α)
      tauto
    rw [hdiff]
    exact Cslib.Language.IsRegular.inf h
      (Cslib.Language.IsRegular.compl Cslib.Language.IsRegular.one)
  · rintro (h | h)
    · exact Cslib.Language.IsRegular.add h Cslib.Language.IsRegular.one
    · have heq : L + (1 : Language α) = (L \ (1 : Language α)) + (1 : Language α) := by
        ext w
        change w ∈ L ∨ w ∈ (1 : Language α) ↔
          (w ∈ L ∧ w ∉ (1 : Language α)) ∨ w ∈ (1 : Language α)
        tauto
      rw [heq]
      exact Cslib.Language.IsRegular.add h Cslib.Language.IsRegular.one

/-- The language `{a^n b^n | n ≥ 1}` over `Bool` (`false = a`, `true = b`). -/
def langAnBn : Language Bool :=
  { w | ∃ n ≥ 1, w = List.replicate n false ++ List.replicate n true }

/-- Membership characterization for `langAnBn`. -/
theorem mem_langAnBn_iff {w : List Bool} :
    w ∈ langAnBn ↔ ∃ n ≥ 1, w = List.replicate n false ++ List.replicate n true := Iff.rfl

/-- The language `{w ∈ {a, b}^* | |w|_a = |w|_b ≥ 1}` over `Bool`. -/
def langEqualAB : Language Bool :=
  { w | 1 ≤ w.count false ∧ w.count false = w.count true }

/-- Membership characterization for `langEqualAB`. -/
theorem mem_langEqualAB_iff {w : List Bool} :
    w ∈ langEqualAB ↔ 1 ≤ w.count false ∧ w.count false = w.count true := Iff.rfl

/-- `langAnBn` is not regular (via Mathlib's `DFA.pumping_lemma`). -/
theorem not_isRegular_langAnBn : ¬ langAnBn.IsRegular := by
  intro hreg
  rcases hreg with ⟨σ, hfin, M, hM⟩
  let _ : Fintype σ := Fintype.ofFinite σ
  let p := Fintype.card σ + 1
  have hmem : List.replicate p false ++ List.replicate p true ∈ M.accepts := by
    rw [hM]
    exact ⟨p, Nat.succ_pos _, rfl⟩
  have hlen : Fintype.card σ ≤ (List.replicate p false ++ List.replicate p true).length := by
    simp only [List.length_append, List.length_replicate, p]
    omega
  obtain ⟨u, v, z, heq, huv, hv, hpump⟩ := M.pumping_lemma hmem hlen
  have hvu : u.length + v.length ≤ p := by omega
  have huv_false : ∀ x ∈ u ++ v, x = false := by
    intro x hx
    have hpref : (u ++ v) <+: List.replicate p false ++ List.replicate p true := by
      refine ⟨z, ?_⟩
      simpa [List.append_assoc] using heq.symm
    have htake :
        (u ++ v) = (List.replicate p false ++ List.replicate p true).take (u ++ v).length := by
      rcases hpref with ⟨t, ht⟩
      rw [← ht, List.take_left]
    have hpref' : (u ++ v) <+: List.replicate p false := by
      rw [htake, List.take_append_of_le_length (by simp [hvu])]
      exact List.take_prefix _ _
    have hx' : x ∈ List.replicate p false := hpref'.subset hx
    exact List.eq_of_mem_replicate hx'
  have hv_false : ∀ x ∈ v, x = false := fun x hx ↦ huv_false x (List.mem_append_right u hx)
  have hmem2 : u ++ v ++ v ++ z ∈ M.accepts := by
    apply hpump
    refine ⟨u ++ v ++ v, ?_, z, rfl, rfl⟩
    refine ⟨u, rfl, v ++ v, ?_, by simp [List.append_assoc]⟩
    exact Language.mem_kstar.mpr ⟨[v, v], by simp, by simp⟩
  rw [hM] at hmem2
  rcases hmem2 with ⟨m, _, hm⟩
  have hcount_orig : (List.replicate p false ++ List.replicate p true).count true = p := by
    simp [List.count_replicate]
  have hcount_v : v.count true = 0 := by
    rw [List.count_eq_zero]
    intro hmem_true
    exact Bool.false_ne_true (hv_false true hmem_true).symm
  have hcount_true : (u ++ v ++ v ++ z).count true = p := by
    have h1 : (u ++ v ++ z).count true = p := by
      rw [← heq]
      exact hcount_orig
    simp only [List.count_append] at h1 ⊢
    omega
  have hcount_false_orig : (List.replicate p false ++ List.replicate p true).count false = p := by
    simp [List.count_replicate]
  have hcount_v_false : v.count false = v.length := by
    rw [List.count_eq_length]
    exact fun b hb ↦ (hv_false b hb).symm
  have hcount_false : (u ++ v ++ v ++ z).count false = p + v.length := by
    have h1 : (u ++ v ++ z).count false = p := by
      rw [← heq]
      exact hcount_false_orig
    simp only [List.count_append] at h1 ⊢
    omega
  have hm_true : (u ++ v ++ v ++ z).count true = m := by
    rw [hm]
    simp [List.count_replicate]
  have hm_false : (u ++ v ++ v ++ z).count false = m := by
    rw [hm]
    simp [List.count_replicate]
  have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
  omega

/-- `langEqualAB` is not regular: its intersection with `a^* b^*` is `langAnBn`. -/
theorem not_isRegular_langEqualAB : ¬ langEqualAB.IsRegular := by
  intro hreg
  apply not_isRegular_langAnBn
  have hstar_a : (KStar.kstar ({[false]} : Language Bool)).IsRegular :=
    Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char false)
  have hstar_b : (KStar.kstar ({[true]} : Language Bool)).IsRegular :=
    Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char true)
  have hab : (KStar.kstar ({[false]} : Language Bool) *
      KStar.kstar ({[true]} : Language Bool)).IsRegular :=
    Cslib.Language.IsRegular.mul hstar_a hstar_b
  have hinter : langEqualAB ⊓ (KStar.kstar ({[false]} : Language Bool) *
      KStar.kstar ({[true]} : Language Bool)) = langAnBn := by
    ext w
    simp only [langEqualAB, langAnBn]
    constructor
    · rintro ⟨⟨h1, heq⟩, u, hu_star, v, hv_star, rfl⟩
      rcases Language.mem_kstar.mp hu_star with ⟨L₁, rfl, hL₁⟩
      rcases Language.mem_kstar.mp hv_star with ⟨L₂, rfl, hL₂⟩
      have hu : ∀ x ∈ L₁.flatten, x = false := by
        intro x hx
        rcases List.mem_flatten.mp hx with ⟨s, hs, hxs⟩
        have hs' : s = [false] := hL₁ s hs
        subst hs'
        simpa using hxs
      have hv : ∀ x ∈ L₂.flatten, x = true := by
        intro x hx
        rcases List.mem_flatten.mp hx with ⟨s, hs, hxs⟩
        have hs' : s = [true] := hL₂ s hs
        subst hs'
        simpa using hxs
      have hu_rep : L₁.flatten = List.replicate L₁.flatten.length false :=
        List.eq_replicate_iff.mpr ⟨rfl, hu⟩
      have hv_rep : L₂.flatten = List.replicate L₂.flatten.length true :=
        List.eq_replicate_iff.mpr ⟨rfl, hv⟩
      rw [hu_rep, hv_rep] at h1 heq
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at h1 heq
      have hlen_eq : L₁.flatten.length = L₂.flatten.length := by
        simpa [List.length_flatten] using heq
      have h1' : 1 ≤ L₁.flatten.length := by
        simpa [List.length_flatten] using h1
      refine ⟨L₁.flatten.length, h1', ?_⟩
      change L₁.flatten ++ L₂.flatten = _
      conv_lhs => rw [hu_rep, hv_rep, ← hlen_eq]
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⟨by simp [List.count_replicate, hn], by simp [List.count_replicate]⟩,
        List.replicate n false, Language.mem_kstar.mpr ?_,
        List.replicate n true, Language.mem_kstar.mpr ?_, rfl⟩
      · refine ⟨List.replicate n [false], ?_, ?_⟩
        · induction n with
          | zero => simp
          | succ k _ => simp [List.replicate_succ]
        · intro s hs; exact List.eq_of_mem_replicate hs
      · refine ⟨List.replicate n [true], ?_, ?_⟩
        · induction n with
          | zero => simp
          | succ k _ => simp [List.replicate_succ]
        · intro s hs; exact List.eq_of_mem_replicate hs
  rw [← hinter]
  exact Cslib.Language.IsRegular.inf hreg hab

/-- Reindex a DFA along an equivalence of state types. -/
private def dfaReindex {α σ τ : Type*} (e : σ ≃ τ) (M : DFA α σ) : DFA α τ where
  step q a := e (M.step (e.symm q) a)
  start := e M.start
  accept := e '' M.accept

private lemma dfaReindex_evalFrom {α σ τ : Type*} (e : σ ≃ τ) (M : DFA α σ) (q : σ) (w : List α) :
    (dfaReindex e M).evalFrom (e q) w = e (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a ws ih =>
    simp only [DFA.evalFrom_cons, dfaReindex, Equiv.symm_apply_apply]
    exact ih (M.step q a)

private lemma dfaReindex_accepts {α σ τ : Type*} (e : σ ≃ τ) (M : DFA α σ) :
    (dfaReindex e M).accepts = M.accepts := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  have heval : (dfaReindex e M).evalFrom (dfaReindex e M).start w = e (M.evalFrom M.start w) :=
    dfaReindex_evalFrom e M M.start w
  rw [heval]
  simp only [dfaReindex, Set.mem_image]
  constructor
  · rintro ⟨q, hq, hEq⟩
    exact e.injective hEq ▸ hq
  · intro h
    exact ⟨M.evalFrom M.start w, h, rfl⟩

/-- Every language with a `Finite` state DFA (at any universe level) is regular. -/
theorem isRegular_of_dfa {α σ : Type*} [Finite σ] (M : DFA α σ) : M.accepts.IsRegular := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨Fin n, inferInstance, dfaReindex e M, dfaReindex_accepts e M⟩

/-- Every language with a `Finite` state NFA (at any universe level) is regular. -/
theorem isRegular_of_nfa {α σ : Type*} [Finite σ] (M : NFA α σ) : M.accepts.IsRegular := by
  rw [← M.toDFA_correct]
  exact isRegular_of_dfa M.toDFA

/-- Every language accepted by a finite-state `εNFA` (at any universe level) is regular. -/
theorem isRegular_of_εNFA {α σ : Type*} [Finite σ] (M : εNFA α σ) : M.accepts.IsRegular := by
  rw [← M.toNFA_correct]
  exact isRegular_of_nfa M.toNFA

/-! ### Primitive-recursive finite-graph reachability -/

/-- Finite-step reachability in a directed graph represented by a list of edges. -/
def listReachable (edges : List (ℕ × ℕ)) (init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | k + 1 =>
    let prev := listReachable edges init k
    prev ++ (edges.filter (fun e ↦ prev.any (fun y ↦ decide (e.1 = y)))).map Prod.snd

theorem mem_listReachable_mono (edges : List (ℕ × ℕ)) (init : List ℕ) {k : ℕ} {x : ℕ}
    (hx : x ∈ listReachable edges init k) : x ∈ listReachable edges init (k + 1) := by
  simp [listReachable, hx]

theorem mem_listReachable_step (edges : List (ℕ × ℕ)) (init : List ℕ) {k x y : ℕ}
    (hx : x ∈ listReachable edges init k) (he : (x, y) ∈ edges) :
    y ∈ listReachable edges init (k + 1) := by
  simp only [listReachable, List.mem_append, List.mem_map, List.mem_filter, List.any_eq_true,
    decide_eq_true_eq]
  right
  exact ⟨(x, y), ⟨he, ⟨x, hx, rfl⟩⟩, rfl⟩

theorem mem_listReachable_of_le (edges : List (ℕ × ℕ)) (init : List ℕ) {k₁ k₂ x : ℕ}
    (hle : k₁ ≤ k₂) (hx : x ∈ listReachable edges init k₁) :
    x ∈ listReachable edges init k₂ := by
  induction hle with
  | refl => exact hx
  | step _ ih => exact mem_listReachable_mono edges init ih

/-- Soundness of `listReachable`: every element reached in `k` steps is reachable via
`Relation.ReflTransGen` from `init`. -/
theorem mem_listReachable_imp_reflTransGen (edges : List (ℕ × ℕ)) (init : List ℕ) (k : ℕ) :
    ∀ x ∈ listReachable edges init k,
      ∃ s ∈ init, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ edges) s x := by
  induction k with
  | zero =>
    intro x hx
    exact ⟨x, hx, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro x hx
    simp only [listReachable, List.mem_append, List.mem_map, List.mem_filter, List.any_eq_true,
      decide_eq_true_eq] at hx
    rcases hx with hx | ⟨⟨u, v⟩, ⟨huv, ⟨y, hy, huy⟩⟩, rfl⟩
    · exact ih x hx
    · subst huy
      rcases ih u hy with ⟨s, hs, hsu⟩
      exact ⟨s, hs, hsu.tail huv⟩

/-- Completeness of `listReachable`: any path of length `≤ k` is captured in `k` steps. -/
theorem reflTransGen_imp_mem_listReachable (edges : List (ℕ × ℕ)) (init : List ℕ)
    {s x : ℕ} (hs : s ∈ init) (h : Relation.ReflTransGen (fun u v ↦ (u, v) ∈ edges) s x) :
    ∃ k, x ∈ listReachable edges init k := by
  induction h with
  | refl => exact ⟨0, hs⟩
  | tail _ huv ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, mem_listReachable_step edges init hk huv⟩

/-- In a graph whose vertices lie in `{0, ..., N - 1}`, every reachable vertex is reached
within `N` steps. -/
theorem mem_listReachable_bound (edges : List (ℕ × ℕ)) (init : List ℕ) (N : ℕ)
    (hinit : ∀ s ∈ init, s < N) (hedges : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    {s x : ℕ} (hs : s ∈ init) (h : Relation.ReflTransGen (fun u v ↦ (u, v) ∈ edges) s x) :
    x ∈ listReachable edges init N := by
  classical
  have hmin : ∃ k, x ∈ listReachable edges init k :=
    reflTransGen_imp_mem_listReachable edges init hs h
  have hlt : ∀ k y, y ∈ listReachable edges init k → y < N := by
    intro k
    induction k with
    | zero => intro y hy; exact hinit y hy
    | succ k ih =>
      intro y hy
      simp only [listReachable, List.mem_append, List.mem_map, List.mem_filter, List.any_eq_true,
        decide_eq_true_eq] at hy
      rcases hy with hy | ⟨e, ⟨he, _⟩, rfl⟩
      · exact ih y hy
      · exact (hedges e he).2
  let S : ℕ → Finset ℕ := fun k ↦ (listReachable edges init k).toFinset
  have hS_mem : ∀ k y, y ∈ S k ↔ y ∈ listReachable edges init k := fun k y ↦ List.mem_toFinset
  have hS_sub : ∀ k, S k ⊆ Finset.range N := by
    intro k y hy
    rw [Finset.mem_range]
    exact hlt k y ((hS_mem k y).mp hy)
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := by
    intro k y hy
    exact (hS_mem (k + 1) y).mpr (mem_listReachable_mono edges init ((hS_mem k y).mp hy))
  have hS_fix : ∀ k, S (k + 1) = S k → ∀ m ≥ k, S m = S k := by
    intro k hfix m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => rfl
    | succ d ih =>
      have hprev : S (k + d) = S k := ih (Nat.le_add_right k d)
      ext y
      rw [hS_mem, hS_mem]
      simp only [listReachable, List.mem_append, List.mem_map, List.mem_filter, List.any_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro (hy | ⟨e, ⟨he, ⟨z, hz, hez⟩⟩, rfl⟩)
        · exact (hS_mem k y).mp (hprev ▸ (hS_mem (k + d) y).mpr hy)
        · have hz' : z ∈ listReachable edges init k :=
            (hS_mem k z).mp (hprev ▸ (hS_mem (k + d) z).mpr hz)
          have he1' : e.1 ∈ listReachable edges init k := hez ▸ hz'
          have hy' : e.2 ∈ S (k + 1) :=
            (hS_mem (k + 1) e.2).mpr (mem_listReachable_step edges init he1' he)
          exact (hS_mem k e.2).mp (hfix ▸ hy')
      · intro hy
        left
        exact (hS_mem (k + d) y).mp (hprev.symm ▸ (hS_mem k y).mpr hy)
  have hex_fix : ∃ k ≤ N, S (k + 1) = S k := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ N + 1, k ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt_sub : S k ⊂ S (k + 1) :=
          lt_of_le_of_ne (hS_mono k) (Ne.symm (hno k (by omega)))
        have hlt_card : (S k).card < (S (k + 1)).card := Finset.card_lt_card hlt_sub
        have ih' := ih (by omega)
        omega
    have h1 := hcard (N + 1) le_rfl
    have h2 : (S (N + 1)).card ≤ (Finset.range N).card := Finset.card_le_card (hS_sub (N + 1))
    rw [Finset.card_range] at h2
    omega
  rcases hex_fix with ⟨k₀, hk₀, hfix⟩
  rcases hmin with ⟨k, hk⟩
  by_cases hkk₀ : k ≤ k₀
  · exact mem_listReachable_of_le edges init (le_trans hkk₀ hk₀) hk
  · have hmem_k₀ : x ∈ S k₀ := by
      rw [← hS_fix k₀ hfix k (Nat.le_of_not_ge hkk₀)]
      exact (hS_mem k x).mpr hk
    exact mem_listReachable_of_le edges init hk₀ ((hS_mem k₀ x).mp hmem_k₀)

/-- `listReachable` is primitive recursive in `(edges, init, k)`. -/
theorem primrec_listReachable :
    Primrec (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ listReachable p.1.1 p.1.2 p.2) := by
  have hrel : PrimrecRel (fun (e : ℕ × ℕ) (prev : List ℕ) ↦ ∃ y ∈ prev, e.1 = y) := by
    have h1 : PrimrecRel (fun (y : ℕ) (e : ℕ × ℕ) ↦ e.1 = y) :=
      PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd) Primrec.fst
    have h2 : PrimrecRel (fun (prev : List ℕ) (e : ℕ × ℕ) ↦ ∃ y ∈ prev, e.1 = y) :=
      PrimrecRel.exists_mem_list h1
    exact h2.comp Primrec.snd Primrec.fst
  have hfilt : Primrec₂ (fun (edges : List (ℕ × ℕ)) (prev : List ℕ) ↦
      edges.filter (fun e ↦ prev.any (fun y ↦ decide (e.1 = y)))) := by
    have hf := PrimrecRel.listFilter (R := fun (e : ℕ × ℕ) (prev : List ℕ) ↦ ∃ y ∈ prev, e.1 = y)
      hrel
    refine Primrec.of_eq hf ?_
    intro ⟨edges, prev⟩
    change List.filter (fun a ↦ decide (∃ y ∈ prev, a.1 = y)) edges =
      List.filter (fun e ↦ prev.any (fun y ↦ decide (e.1 = y))) edges
    congr 1
    funext e
    by_cases h : e.1 ∈ prev
    · have h1 : decide (∃ y ∈ prev, e.1 = y) = true := decide_eq_true ⟨e.1, h, rfl⟩
      have h2 : (prev.any (fun y ↦ decide (e.1 = y))) = true :=
        List.any_eq_true.mpr ⟨e.1, h, decide_eq_true rfl⟩
      rw [h1, h2]
    · have h1 : decide (∃ y ∈ prev, e.1 = y) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨y, hy, rfl⟩
        exact h hy
      have h2 : (prev.any (fun y ↦ decide (e.1 = y))) = false := by
        rw [Bool.eq_false_iff]
        intro ha
        rcases List.any_eq_true.mp ha with ⟨y, hy, hey⟩
        exact h (of_decide_eq_true hey ▸ hy)
      rw [h1, h2]
  have hstep : Primrec₂ (fun (a : List (ℕ × ℕ) × List ℕ) (ih : ℕ × List ℕ) ↦
      ih.2 ++ (a.1.filter (fun e ↦ ih.2.any (fun y ↦ decide (e.1 = y)))).map Prod.snd) := by
    have h1 : Primrec (fun p : (List (ℕ × ℕ) × List ℕ) × (ℕ × List ℕ) ↦
        p.1.1.filter (fun e ↦ p.2.2.any (fun y ↦ decide (e.1 = y)))) :=
      hfilt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have h2 : Primrec (fun p : (List (ℕ × ℕ) × List ℕ) × (ℕ × List ℕ) ↦
        (p.1.1.filter (fun e ↦ p.2.2.any (fun y ↦ decide (e.1 = y)))).map Prod.snd) :=
      Primrec.list_map h1 (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) h2
  have hrec := Primrec.nat_rec'
    (f := fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ p.2)
    (g := fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ p.1.2)
    (h := fun p ih ↦ ih.2 ++
      (p.1.1.filter (fun e ↦ ih.2.any (fun y ↦ decide (e.1 = y)))).map Prod.snd)
    Primrec.snd (Primrec.snd.comp Primrec.fst)
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine Primrec.of_eq hrec ?_
  rintro ⟨⟨edges, init⟩, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [listReachable]
    rw [← ih]

end Papers.arxiv_2309_02749
