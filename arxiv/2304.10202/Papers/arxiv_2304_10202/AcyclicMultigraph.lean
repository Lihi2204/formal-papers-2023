module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10202.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Section 3: Acyclic Directed Multigraphs and Upper Bounds on $h_\mu$ and $h_\omega$

This module formalizes Theorem 3.1 and Corollary 3.2 of
Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, and Yacong Zhou, *Bounds on Maximum
Weight Directed Cut* (`arXiv:2304.10202`), proving $h_\mu(m) \le m/4 + O(m^{3/4})$ and
$h_\omega(w) \le w/4 + O(w^{3/4})$.

## Main declarations

- `circMult`, `acycMult`, `acycArcFormula`, `isAcyclic_multiplicityQuiver_acycMult`,
  `six_dvd_acycArcFormula_num`, `quiverArcCount_acycMult`, `eight_mul_quiverMac_circMult_le`,
  `eight_mul_quiverMac_acycMult_le`, `acycArcFormula_pred_le`, `acycArcFormula_sub_pred_le`,
  `exists_sub_mult_eq_card`, `exists_acyclic_multigraph_mac_le`, `hMu_bddAbove`,
  `hMu_le_quarter_add_rpow`, `hOmega_bddAbove`, `hOmega_nat_le_hMu`, `hOmega_div_antitone`,
  `hOmega_le_quarter_add_rpow`, `exists_inWeightClassOmega_scale_of_isAcyclic`,
  `hOmega_three_halves`, `hOmega_two_le_one`, `not_monotoneOn_hOmega` (all in
  `Papers.arxiv_2304_10202`).

## Source correspondence

- `main.tex` (`arXiv:2304.10202`): Section 1 (`main.tex:209, 211`) &
  Section 3 (`main.tex:514`: `exists_inWeightClassOmega_scale_of_isAcyclic`, `hOmega_nat_le_hMu`);
  Theorem 3.1 (, `main.tex:522–641`: `circMult`..`hMu_le_quarter_add_rpow`);
  Corollary 3.2 (`main.tex:642–645`: `hOmega_div_antitone`, `hOmega_le_quarter_add_rpow`).

## Formalization Notes

In `main.tex:211, 642`, Corollary 3.2 invokes "monotonicity of $h_\omega(w)$", whereas $h_\omega$ is
not non-decreasing on $[1, \infty)$ (`not_monotoneOn_hOmega`): $h_\omega(3/2) = 3/2$
(`hOmega_three_halves`, any member of $\mathcal{D}_\omega(3/2)$ has one arc of weight $3/2$), while
the unit-weight 2-path $0 \to 1 \to 2$ witnesses $h_\omega(2) \le 1 < 3/2$ (`hOmega_two_le_one`).
Corollary 3.2 holds via normalized ratio monotonicity $w \mapsto h_\omega(w) / w$, which is
non-increasing on $[1, \infty)$ (`hOmega_div_antitone`).
-/

public section

namespace Papers.arxiv_2304_10202

open Finset

/-! ### Circulant and Acyclic Directed Multigraph Construction -/

/-- Circulant directed multigraph multiplicity (`main.tex:532–538`): for
$q = \lfloor\sqrt{n}\rfloor$, each pair $(u, v)$ with cyclic forward distance
$d = (v - u) \bmod n \in [1, q)$ receives multiplicity $q - d$. -/
def circMult (n : ℕ) (u v : Fin n) : ℕ :=
  let d := (v.1 + n - u.1) % n
  if 1 ≤ d ∧ d < Nat.sqrt n then Nat.sqrt n - d else 0

lemma circMult_def (n : ℕ) (u v : Fin n) :
    circMult n u v = let d := (v.1 + n - u.1) % n
      if 1 ≤ d ∧ d < Nat.sqrt n then Nat.sqrt n - d else 0 := by rfl

/-- Acyclic directed multigraph multiplicity $D_n$ (`main.tex:545`): forward arcs $u < v$ of
`circMult n`. -/
def acycMult (n : ℕ) (u v : Fin n) : ℕ := if u < v then circMult n u v else 0

lemma acycMult_def (n : ℕ) (u v : Fin n) :
    acycMult n u v = if u < v then circMult n u v else 0 := by rfl

/-- Closed-form arc count $f(n) = (3 n q^2 - 3 n q - q^3 + q) / 6$ with
$q = \lfloor\sqrt{n}\rfloor$ for $D_n$ (`main.tex:552, 593`). -/
def acycArcFormula (n : ℕ) : ℕ :=
  (3 * n * (Nat.sqrt n) ^ 2 - 3 * n * Nat.sqrt n - (Nat.sqrt n) ^ 3 + Nat.sqrt n) / 6

lemma acycArcFormula_def (n : ℕ) :
    acycArcFormula n = (3 * n * (Nat.sqrt n) ^ 2 - 3 * n * Nat.sqrt n -
      (Nat.sqrt n) ^ 3 + Nat.sqrt n) / 6 := by rfl

private lemma quiverArcCount_multiplicityQuiver {n : ℕ} (μ : Fin n → Fin n → ℕ) :
    quiverArcCount (MultiplicityQuiver μ) = ∑ u : Fin n, ∑ v : Fin n, μ u v := by
  rw [quiverArcCount_def]; exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ Fintype.card_fin _

private lemma quiverDicutSize_multiplicityQuiver {n : ℕ} (μ : Fin n → Fin n → ℕ)
    (X Y : Finset (MultiplicityQuiver μ)) :
    quiverDicutSize X Y = ∑ u ∈ X, ∑ v ∈ Y, μ u v := by
  rw [quiverDicutSize_def]; exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ Fintype.card_fin _

private lemma quiverDicutSize_multiplicityQuiver_eq {n : ℕ} (μ : Fin n → Fin n → ℕ)
    (X : Finset (Fin n)) :
    let e : Fin n ≃ MultiplicityQuiver μ := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    quiverDicutSize (X.map e.toEmbedding) (X.map e.toEmbedding)ᶜ = ∑ u ∈ X, ∑ v ∈ Xᶜ, μ u v := by
  intro e
  have hc : (X.map e.toEmbedding)ᶜ = Xᶜ.map e.toEmbedding := by ext v; simp [e]
  rw [quiverDicutSize_def, hc, sum_map]
  exact sum_congr rfl fun u _ ↦ by
    rw [sum_map]; exact sum_congr rfl fun v _ ↦ Fintype.card_fin _

private lemma quiverMac_mono_le {n : ℕ} {μ₁ μ₂ : Fin n → Fin n → ℕ}
    (hle : ∀ u v, μ₁ u v ≤ μ₂ u v) :
    quiverMac (MultiplicityQuiver μ₁) ≤ quiverMac (MultiplicityQuiver μ₂) :=
  quiverMac_le_iff.mpr fun X ↦ (by
    let e₁ : Fin n ≃ MultiplicityQuiver μ₁ := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e₂ : Fin n ≃ MultiplicityQuiver μ₂ := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let X₀ : Finset (Fin n) := X.map e₁.symm.toEmbedding
    have hX : X = X₀.map e₁.toEmbedding := by ext v; simp [X₀, e₁]
    rw [hX, quiverDicutSize_multiplicityQuiver_eq μ₁ X₀]
    exact (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ hle u v).trans
      ((quiverDicutSize_multiplicityQuiver_eq μ₂ X₀) ▸
        quiverDicutSize_compl_le_quiverMac (X₀.map e₂.toEmbedding)))

private lemma isAcyclic_multiplicityQuiver_of_lt {n : ℕ} {μ : Fin n → Fin n → ℕ}
    (hlt : ∀ u v : Fin n, 0 < μ u v → u < v) :
    @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ := by
  rw [TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero]
  have hpath : ∀ {a b : MultiplicityQuiver μ} (p : Quiver.Path a b),
      p.length = 0 ∨ (a : Fin n).1 < (b : Fin n).1 := fun p ↦ by
    induction p with
    | nil => exact Or.inl rfl
    | @cons c b q e ih =>
      have hcb : (c : Fin n).1 < (b : Fin n).1 := hlt c b (Nat.pos_of_ne_zero (Fin.pos e).ne')
      rcases ih with h0 | hac
      · cases q with | nil => exact Or.inr hcb | cons _ _ => simp at h0
      · exact Or.inr (hac.trans hcb)
  intro a p; rcases hpath p with h0 | hlt_self <;> [exact h0; exact absurd hlt_self (lt_irrefl _)]

/-- The directed multigraph `acycMult n` is acyclic since every arc strictly increases vertex
index (`main.tex:545`). -/
theorem isAcyclic_multiplicityQuiver_acycMult (n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver (acycMult n)) _ := by
  refine isAcyclic_multiplicityQuiver_of_lt fun u v hpos ↦ ?_
  rw [acycMult_def] at hpos
  split_ifs at hpos with hlt <;> [exact hlt; exact absurd hpos (by omega)]

private lemma two_le_sqrt_of_four_le {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.sqrt n :=
  (Nat.le_sqrt).mpr (by omega)

private lemma sqrt_lt_of_four_le {n : ℕ} (hn : 4 ≤ n) : Nat.sqrt n < n := by
  have := two_le_sqrt_of_four_le hn; have := Nat.sqrt_le n; nlinarith

private lemma sum_range_int (q : ℕ) :
    2 * ∑ d ∈ range q, (d : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
  induction q with | zero => simp | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_sq_int (q : ℕ) :
    6 * ∑ d ∈ range q, (d : ℤ) ^ 2 = (q : ℤ) * ((q : ℤ) - 1) * (2 * (q : ℤ) - 1) := by
  induction q with | zero => simp | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma acycArcFormula_num_le {n q : ℕ} (hq2 : 2 ≤ q) (hqn : q ≤ n) :
    q ^ 3 + 3 * n * q ≤ 3 * n * q ^ 2 := by
  zify; rw [pow_succ, sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hqn : (q : ℤ) ≤ n))
    (show (0 : ℤ) ≤ q * (q - 1) by nlinarith [(by exact_mod_cast hq2 : (2 : ℤ) ≤ q)])]

private lemma six_mul_sum_Ico_acyc {n q : ℕ} (hq2 : 2 ≤ q) (hqn : q ≤ n) :
    6 * (∑ d ∈ Ico 1 q, (n - d) * (q - d) : ℕ) = 3 * n * q ^ 2 - 3 * n * q - q ^ 3 + q := by
  have hsub1 : 3 * n * q ≤ 3 * n * q ^ 2 :=
    Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_self q)
  have hsub2 : q ^ 3 ≤ 3 * n * q ^ 2 - 3 * n * q := by
    have := acycArcFormula_num_le hq2 hqn; omega
  have hz : (6 * (∑ d ∈ Ico 1 q, (n - d) * (q - d) : ℕ) : ℤ) =
      3 * (n : ℤ) * q ^ 2 - 3 * (n : ℤ) * q - (q : ℤ) ^ 3 + q := by
    have hcast : (∑ d ∈ Ico 1 q, ((n - d) * (q - d) : ℕ) : ℤ) =
        ∑ d ∈ Ico 1 q, ((n : ℤ) - d) * (q - d) := by
      push_cast; refine sum_congr rfl fun d hd ↦ ?_
      have hdq : d ≤ q := (mem_Ico.mp hd).2.le
      rw [Nat.cast_sub (hdq.trans hqn), Nat.cast_sub hdq]
    have hsplit : ∑ d ∈ range q, ((n : ℤ) - d) * (q - d) =
        (n : ℤ) * q + ∑ d ∈ Ico 1 q, ((n : ℤ) - d) * (q - d) := by
      rw [show range q = insert 0 (Ico 1 q) from by ext; simp; omega, sum_insert (by simp)]; ring
    have hexp : ∑ d ∈ range q, ((n : ℤ) - d) * (q - d) = (q : ℤ) * (n * q) -
        ((n : ℤ) + q) * (∑ d ∈ range q, (d : ℤ)) + ∑ d ∈ range q, (d : ℤ) ^ 2 := by
      rw [show (∑ d ∈ range q, ((n : ℤ) - d) * (q - d)) = ∑ d ∈ range q,
          ((n : ℤ) * q - ((n : ℤ) + q) * d + (d : ℤ) ^ 2) from sum_congr rfl fun _ _ ↦ by ring,
        sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    rw [Nat.cast_sum, hcast,
      show 6 * ∑ d ∈ Ico 1 q, ((n : ℤ) - d) * (q - d) = 6 * q * (n * q) -
        3 * (n + q) * (2 * ∑ d ∈ range q, (d : ℤ)) + (6 * ∑ d ∈ range q, (d : ℤ) ^ 2) -
        6 * n * q by linarith [hsplit, hexp], sum_range_int q, sum_range_sq_int q]; ring
  have hrhs : ((3 * n * q ^ 2 - 3 * n * q - q ^ 3 + q : ℕ) : ℤ) =
      3 * (n : ℤ) * q ^ 2 - 3 * (n : ℤ) * q - (q : ℤ) ^ 3 + q := by
    rw [Nat.cast_add, Nat.cast_sub hsub2, Nat.cast_sub hsub1]; push_cast; ring
  exact_mod_cast hz.trans hrhs.symm

/-- For every $n \ge 4$, the numerator of `acycArcFormula n` is divisible by $6$. -/
theorem six_dvd_acycArcFormula_num (n : ℕ) (hn : 4 ≤ n) :
    6 ∣ 3 * n * (Nat.sqrt n) ^ 2 - 3 * n * Nat.sqrt n - (Nat.sqrt n) ^ 3 + Nat.sqrt n :=
  ⟨∑ d ∈ Ico 1 (Nat.sqrt n), (n - d) * (Nat.sqrt n - d),
    (six_mul_sum_Ico_acyc (two_le_sqrt_of_four_le hn) (le_of_lt (sqrt_lt_of_four_le hn))).symm⟩

private lemma six_mul_acycArcFormula {n : ℕ} (hn : 4 ≤ n) :
    6 * acycArcFormula n =
      3 * n * (Nat.sqrt n) ^ 2 - 3 * n * Nat.sqrt n - (Nat.sqrt n) ^ 3 + Nat.sqrt n := by
  rw [acycArcFormula_def]; exact Nat.mul_div_cancel' (six_dvd_acycArcFormula_num n hn)

/-- Exact arc count $|A(D_n)| = (3 n q^2 - 3 n q - q^3 + q) / 6$ for $n \ge 4$
(`main.tex:547–553`). -/
theorem quiverArcCount_acycMult (n : ℕ) (hn : 4 ≤ n) :
    quiverArcCount (MultiplicityQuiver (acycMult n)) = acycArcFormula n := by
  set q := Nat.sqrt n with hq_def; have hqn : q < n := sqrt_lt_of_four_le hn
  have hpt : ∀ u v : Fin n,
      acycMult n u v = if u < v ∧ v.1 - u.1 < q then q - (v.1 - u.1) else 0 := fun u v ↦ by
    rw [acycMult_def, circMult_def]; by_cases huv : u < v
    · have hmod : (v.1 + n - u.1) % n = v.1 - u.1 := by
        rw [show v.1 + n - u.1 = v.1 - u.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp only [huv, ↓reduceIte, hmod, ← hq_def]
      by_cases hdq : v.1 - u.1 < q <;> simp [show 1 ≤ v.1 - u.1 by omega, hdq]
    · simp [huv]
  have hrow : ∀ u : Fin n, (∑ v : Fin n, acycMult n u v) =
      ∑ d ∈ Ico 1 q, if u.1 + d < n then q - d else 0 := fun u ↦ by
    simp_rw [hpt u]; rw [← sum_filter, ← sum_filter]
    refine Finset.sum_bij (fun v _ ↦ v.1 - u.1)
      (fun v hv ↦ by
        simp only [mem_filter, mem_univ, true_and, mem_Ico] at hv ⊢
        have : u.1 < v.1 := hv.1; exact ⟨⟨by omega, hv.2⟩, by have := v.2; omega⟩)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
        have : u.1 < v₁.1 := hv₁.1; have : u.1 < v₂.1 := hv₂.1; exact Fin.ext (by omega))
      (fun d hd ↦ by
        simp only [mem_filter, mem_Ico] at hd
        exact ⟨⟨u.1 + d, hd.2⟩, by simp only [mem_filter, mem_univ, true_and]; exact
          ⟨Fin.mk_lt_mk.mpr (by omega), by omega⟩, by change u.1 + d - u.1 = d; omega⟩)
      (fun _ _ ↦ rfl)
  have hcount : quiverArcCount (MultiplicityQuiver (acycMult n)) =
      ∑ d ∈ Ico 1 q, (n - d) * (q - d) := by
    rw [quiverArcCount_multiplicityQuiver]; simp_rw [hrow]; rw [sum_comm]
    refine sum_congr rfl fun d hd ↦ ?_
    have hdn : d < n := lt_trans (mem_Ico.mp hd).2 hqn
    have hcard : (univ.filter (fun u : Fin n ↦ u.1 + d < n)).card = n - d := by
      rw [← card_range (n - d)]
      exact card_bij (fun u _ ↦ u.1) (fun u hu ↦ by simp at hu ⊢; omega)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by simp at hk; omega⟩, by simp at hk ⊢; omega, rfl⟩)
    rw [← sum_filter, sum_const, smul_eq_mul, hcard]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) (by
    rw [hcount, six_mul_sum_Ico_acyc (two_le_sqrt_of_four_le hn) hqn.le, six_mul_acycArcFormula hn])

/-! ### Regularity and Double-Counting Maximum Cut Bound -/

private lemma sub_mod_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split_ifs with hle
  · rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_mod_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma sh_bijective {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) :
    Function.Bijective (fun i : Fin n ↦ (⟨(i.1 + a) % n, Nat.mod_lt _ hn⟩ : Fin n)) :=
  ⟨fun i₁ i₂ h ↦ Fin.ext (by
    have hi : (i₁.1 + a) % n = (i₂.1 + a) % n := congrArg Fin.val h
    rw [add_mod_eq i₁.2 ha, add_mod_eq i₂.2 ha] at hi; split_ifs at hi <;> omega),
   fun u ↦ ⟨⟨(u.1 + n - a) % n, Nat.mod_lt _ hn⟩, Fin.ext (by
    change ((u.1 + n - a) % n + a) % n = u.1
    rw [add_mod_eq (Nat.mod_lt _ hn) ha, sub_mod_eq u.2 ha]; split_ifs <;> omega)⟩⟩

private lemma sum_circMult_out_eq_in (n : ℕ) (hn : 0 < n) (u : Fin n) :
    ∑ v : Fin n, circMult n u v = ∑ v : Fin n, circMult n v u := by
  let g : Fin n → Fin n := fun v ↦ ⟨(u.1 + n - v.1) % n, Nat.mod_lt _ hn⟩
  have hg : Function.Bijective g := ⟨fun v₁ v₂ h ↦ Fin.ext (by
      have hv : (u.1 + n - v₁.1) % n = (u.1 + n - v₂.1) % n := congrArg Fin.val h
      rw [sub_mod_eq u.2 v₁.2, sub_mod_eq u.2 v₂.2] at hv; split_ifs at hv <;> omega),
    fun d ↦ ⟨g d, Fin.ext (by
      dsimp only [g]; rw [sub_mod_eq u.2 (Nat.mod_lt _ hn), sub_mod_eq u.2 d.2]
      split_ifs <;> omega)⟩⟩
  let w : Fin n → ℕ := fun d ↦ if 1 ≤ d.1 ∧ d.1 < Nat.sqrt n then Nat.sqrt n - d.1 else 0
  have hout : ∑ d : Fin n, w d = ∑ v : Fin n, circMult n u v :=
    Fintype.sum_bijective (fun d : Fin n ↦ ⟨(d.1 + u.1) % n, Nat.mod_lt _ hn⟩)
      (sh_bijective hn u.2) w (fun v ↦ circMult n u v) fun d ↦ by
        have hmod : ((d.1 + u.1) % n + n - u.1) % n = d.1 := by
          rw [sub_mod_eq (Nat.mod_lt _ hn) u.2, add_mod_eq d.2 u.2]; split_ifs <;> omega
        rw [circMult_def]; dsimp only [w]; rw [hmod]
  exact hout.symm.trans (Fintype.sum_bijective g hg _ w fun _ ↦ rfl).symm

private lemma quiverDicutSize_circMult_symm (n : ℕ) (hn : 0 < n) (X : Finset (Fin n)) :
    (∑ u ∈ X, ∑ v ∈ Xᶜ, circMult n u v) = ∑ u ∈ Xᶜ, ∑ v ∈ X, circMult n u v := by
  have hreg : ∑ u ∈ X, ∑ v : Fin n, circMult n u v = ∑ u ∈ X, ∑ v : Fin n, circMult n v u :=
    sum_congr rfl fun u _ ↦ sum_circMult_out_eq_in n hn u
  have hsplit : ∀ F : Fin n → Fin n → ℕ, ∑ u ∈ X, ∑ v : Fin n, F u v =
      (∑ u ∈ X, ∑ v ∈ X, F u v) + ∑ u ∈ X, ∑ v ∈ Xᶜ, F u v := fun F ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ ↦ by rw [← sum_union disjoint_compl_right, union_compl]
  have h1 : ∑ u ∈ X, ∑ v ∈ X, circMult n v u = ∑ u ∈ X, ∑ v ∈ X, circMult n u v := sum_comm
  have h2 : ∑ u ∈ X, ∑ v ∈ Xᶜ, circMult n v u = ∑ u ∈ Xᶜ, ∑ v ∈ X, circMult n u v := sum_comm
  rw [hsplit (circMult n), hsplit (fun u v ↦ circMult n v u), h1, h2] at hreg
  exact Nat.add_left_cancel hreg

private lemma sum_triples_diff (q : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ range q, ∑ b ∈ range q, if a < b then f (b - a) else 0) =
      ∑ d ∈ Ico 1 q, (q - d) * f d := by
  have hrow : ∀ a ∈ range q, (∑ b ∈ range q, if a < b then f (b - a) else 0) =
      ∑ d ∈ Ico 1 q, if a + d < q then f d else 0 := fun a ha ↦ by
    have haq := mem_range.mp ha; rw [← sum_filter, ← sum_filter]
    refine Finset.sum_bij (fun b _ ↦ b - a)
      (fun b hb ↦ by simp only [mem_filter, mem_range, mem_Ico] at hb ⊢; omega)
      (fun b₁ hb₁ b₂ hb₂ h ↦ by simp only [mem_filter, mem_range] at hb₁ hb₂; omega)
      (fun d hd ↦ by
        simp only [mem_filter, mem_Ico] at hd
        exact ⟨a + d, by simp only [mem_filter, mem_range]; omega, by omega⟩) (fun _ _ ↦ rfl)
  rw [sum_congr rfl hrow, sum_comm]
  exact sum_congr rfl fun d _ ↦ by
    rw [← sum_filter, sum_const, smul_eq_mul,
      show (range q).filter (· + d < q) = range (q - d) from by ext; simp; omega, card_range]

private lemma sum_cut_circMult_eq_triples {n : ℕ} (hn : 4 ≤ n) (A B : Finset (Fin n)) :
    (∑ u ∈ A, ∑ v ∈ B, circMult n u v) =
      ∑ i : Fin n, ∑ a ∈ range (Nat.sqrt n), ∑ b ∈ range (Nat.sqrt n),
        if a < b ∧ ⟨(i.1 + a) % n, Nat.mod_lt _ (by omega)⟩ ∈ A ∧
            ⟨(i.1 + b) % n, Nat.mod_lt _ (by omega)⟩ ∈ B then 1 else 0 := by
  classical
  set q := Nat.sqrt n; have hn0 : 0 < n := (by omega); have hqn : q < n := sqrt_lt_of_four_le hn
  let sh : Fin n → ℕ → Fin n := fun i c ↦ ⟨(i.1 + c) % n, Nat.mod_lt _ hn0⟩
  let g : ℕ → ℕ := fun d ↦ ∑ u ∈ A, if sh u d ∈ B then 1 else 0
  have hrhs : (∑ i : Fin n, ∑ a ∈ range q, ∑ b ∈ range q,
        if a < b ∧ sh i a ∈ A ∧ sh i b ∈ B then 1 else 0) = ∑ d ∈ Ico 1 q, (q - d) * g d := by
    rw [sum_comm]; simp_rw [sum_comm (s := univ) (t := range q)]
    have hinner : ∀ a ∈ range q, ∀ b ∈ range q,
        (∑ i : Fin n, if a < b ∧ sh i a ∈ A ∧ sh i b ∈ B then 1 else 0) =
          if a < b then g (b - a) else 0 := fun a ha b _ ↦ by
      by_cases hab : a < b
      · have hcomp : ∀ i : Fin n, sh i b = sh (sh i a) (b - a) := fun i ↦ Fin.ext (by
          dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hab.le])
        simp only [hab, true_and, ↓reduceIte]; simp_rw [hcomp]
        rw [Fintype.sum_bijective (fun i : Fin n ↦ sh i a)
          (sh_bijective hn0 ((mem_range.mp ha).trans hqn)) _
          (fun u : Fin n ↦ if u ∈ A ∧ sh u (b - a) ∈ B then 1 else 0) (fun _ ↦ rfl)]
        simp_rw [show ∀ u : Fin n, (if u ∈ A ∧ sh u (b - a) ∈ B then 1 else 0) =
          if u ∈ A then (if sh u (b - a) ∈ B then 1 else 0) else 0 from
            fun _ ↦ by split_ifs <;> simp_all]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      · simp [hab]
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hinner a ha b hb, sum_triples_diff]
  have hrow : ∀ u : Fin n, (∑ v ∈ B, circMult n u v) =
      ∑ d ∈ Ico 1 q, if sh u d ∈ B then q - d else 0 := fun u ↦ by
    rw [show ∑ v ∈ B, circMult n u v = ∑ v : Fin n, if v ∈ B then circMult n u v else 0 from by
        rw [← sum_filter]; congr 1; ext; simp,
      ← Fintype.sum_bijective (fun d : Fin n ↦ sh d u.1) (sh_bijective hn0 u.2)
        (fun d : Fin n ↦ if 1 ≤ d.1 ∧ d.1 < q then (if sh u d.1 ∈ B then q - d.1 else 0) else 0)
        (fun v : Fin n ↦ if v ∈ B then circMult n u v else 0) (fun d ↦ by
          have hmod : ((d.1 + u.1) % n + n - u.1) % n = d.1 := by
            rw [sub_mod_eq (Nat.mod_lt _ hn0) u.2, add_mod_eq d.2 u.2]; split_ifs <;> omega
          have hsh : sh u d.1 = sh d u.1 := Fin.ext (by dsimp only [sh]; rw [add_comm])
          rw [circMult_def]
          by_cases hm : sh u d.1 ∈ B
          · simp only [hm, hsh ▸ hm, ↓reduceIte]; dsimp only [sh]; rw [hmod]
          · simp [hm, show sh d u.1 ∉ B from hsh ▸ hm])]
    rw [show (∑ d : Fin n, if 1 ≤ d.1 ∧ d.1 < q then
          (if sh u d.1 ∈ B then q - d.1 else 0) else 0) =
        ∑ d ∈ univ.filter (fun d : Fin n ↦ 1 ≤ d.1 ∧ d.1 < q),
          if sh u d.1 ∈ B then q - d.1 else 0 from (sum_filter _ _).symm]
    exact Finset.sum_bij (fun d _ ↦ d.1) (fun d hd ↦ mem_Ico.mpr (by simpa using hd))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun d hd ↦ ⟨⟨d, (mem_Ico.mp hd).2.trans hqn⟩,
        by simp [mem_Ico.mp hd], rfl⟩) (fun _ _ ↦ rfl)
  rw [show (∑ u ∈ A, ∑ v ∈ B, circMult n u v) = ∑ d ∈ Ico 1 q, (q - d) * g d from by
    simp_rw [hrow]; rw [sum_comm]; exact sum_congr rfl fun d _ ↦ by
      simp_rw [show ∀ u : Fin n, (if sh u d ∈ B then q - d else 0) =
        (q - d) * (if sh u d ∈ B then 1 else 0) from fun _ ↦ by split_ifs <;> ring, ← mul_sum]; rfl]
  exact hrhs.symm

private lemma four_mul_cut_triples_le {n q : ℕ} (X : Finset (Fin n)) (sh : ℕ → Fin n) :
    4 * (∑ a ∈ range q, ∑ b ∈ range q,
      if a < b ∧ ((sh a ∈ X ∧ sh b ∉ X) ∨ (sh a ∉ X ∧ sh b ∈ X)) then 1 else 0) ≤ q ^ 2 := by
  let S := (range q).filter (fun a ↦ sh a ∈ X); let T := (range q).filter (fun a ↦ sh a ∉ X)
  have hST : S.card + T.card = q := by
    rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      show S ∪ T = range q from by ext x; simp only [S, T, mem_union, mem_filter]; tauto,
      card_range]
  have h2 : 2 * (∑ a ∈ range q, ∑ b ∈ range q,
        if a < b ∧ ((sh a ∈ X ∧ sh b ∉ X) ∨ (sh a ∉ X ∧ sh b ∈ X)) then 1 else 0) =
      (∑ a ∈ range q, ∑ b ∈ range q, if sh a ∈ X ∧ sh b ∉ X then 1 else 0) +
      (∑ a ∈ range q, ∑ b ∈ range q, if sh a ∉ X ∧ sh b ∈ X then 1 else 0) := by
    rw [two_mul]; nth_rw 2 [sum_comm]; rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ by
      rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun b _ ↦ ?_
      by_cases ha : sh a ∈ X <;> by_cases hb : sh b ∈ X <;>
        [simp [ha, hb]; rcases lt_or_gt_of_ne (show a ≠ b from fun h ↦ hb (h ▸ ha)) with h | h;
         rcases lt_or_gt_of_ne (show a ≠ b from fun h ↦ ha (h ▸ hb)) with h | h; simp [ha, hb]] <;>
        simp [ha, hb, h, not_lt.mpr h.le]
  have hprod : ∀ P Q : ℕ → Prop, [DecidablePred P] → [DecidablePred Q] →
      (∑ a ∈ range q, ∑ b ∈ range q, if P a ∧ Q b then 1 else 0) =
        ((range q).filter P).card * ((range q).filter Q).card := fun P Q _ _ ↦ by
    have : ∀ a ∈ range q, (∑ b ∈ range q, if P a ∧ Q b then 1 else 0) =
        if P a then ((range q).filter Q).card else 0 := fun a _ ↦ by by_cases ha : P a <;> simp [ha]
    rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]
  rw [hprod (fun a ↦ sh a ∈ X) (fun b ↦ sh b ∉ X),
    hprod (fun a ↦ sh a ∉ X) (fun b ↦ sh b ∈ X)] at h2
  have h4 : 4 * (S.card * T.card) ≤ (S.card + T.card) ^ 2 := by
    zify; nlinarith [sq_nonneg ((S.card : ℤ) - T.card)]
  rw [hST] at h4; rw [mul_comm T.card S.card] at h2; dsimp only [S, T] at h4 h2; omega

/-- Maximum directed cut upper bound $8\,\mathrm{mac}(D) \le n q^2$ for the regular circulant
multigraph `circMult n` (`main.tex:540–543`). -/
theorem eight_mul_quiverMac_circMult_le (n : ℕ) (hn : 4 ≤ n) :
    8 * quiverMac (MultiplicityQuiver (circMult n)) ≤ n * (Nat.sqrt n) ^ 2 := by
  classical
  set q := Nat.sqrt n; have hn0 : 0 < n := by omega
  have hle : ∀ X : Finset (Fin n), 8 * (∑ u ∈ X, ∑ v ∈ Xᶜ, circMult n u v) ≤ n * q ^ 2 := fun X ↦ by
    have hsymm := quiverDicutSize_circMult_symm n hn0 X
    let sh : Fin n → ℕ → Fin n := fun i c ↦ ⟨(i.1 + c) % n, Nat.mod_lt _ hn0⟩
    have hdouble : (∑ u ∈ X, ∑ v ∈ Xᶜ, circMult n u v) + (∑ u ∈ Xᶜ, ∑ v ∈ X, circMult n u v) =
        ∑ i : Fin n, ∑ a ∈ range q, ∑ b ∈ range q,
          if a < b ∧ ((sh i a ∈ X ∧ sh i b ∉ X) ∨ (sh i a ∉ X ∧ sh i b ∈ X)) then 1 else 0 := by
      rw [sum_cut_circMult_eq_triples hn X Xᶜ, sum_cut_circMult_eq_triples hn Xᶜ X,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_add_distrib]; refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_add_distrib]; refine sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a < b <;> by_cases ha : sh i a ∈ X <;> by_cases hb : sh i b ∈ X <;>
        simp [sh, hab, ha, hb]
    have hsum4 := (sum_le_sum fun i _ ↦ four_mul_cut_triples_le X (sh i)).trans_eq
      (show (∑ _ : Fin n, q ^ 2) = n * q ^ 2 by simp)
    rw [← mul_sum, ← hdouble] at hsum4; omega
  rw [quiverMac_eq_sup]
  obtain ⟨X, -, hX⟩ := Finset.exists_mem_eq_sup
    (univ : Finset (Finset (MultiplicityQuiver (circMult n)))) ⟨∅, mem_univ ∅⟩
    (fun Y ↦ quiverDicutSize Y Yᶜ)
  rw [hX, quiverDicutSize_multiplicityQuiver]; exact hle X

/-- Maximum directed cut upper bound $8\,\mathrm{mac}(D_n) \le n q^2$ for the acyclic
multigraph `acycMult n` (`main.tex:558–559`). -/
theorem eight_mul_quiverMac_acycMult_le (n : ℕ) (hn : 4 ≤ n) :
    8 * quiverMac (MultiplicityQuiver (acycMult n)) ≤ n * (Nat.sqrt n) ^ 2 := by
  have hmono : quiverMac (MultiplicityQuiver (acycMult n)) ≤
      quiverMac (MultiplicityQuiver (circMult n)) :=
    quiverMac_mono_le fun u v ↦ by rw [acycMult_def]; split_ifs <;> omega
  exact (Nat.mul_le_mul_left 8 hmono).trans (eight_mul_quiverMac_circMult_le n hn)

/-! ### Step Bound, Sub-multigraph Trimming, and Theorem 3.1 -/

private lemma six_mul_acycArcFormula_int {n : ℕ} (hn : 4 ≤ n) :
    (6 * acycArcFormula n : ℤ) =
      3 * (n : ℤ) * (Nat.sqrt n : ℤ) ^ 2 - 3 * (n : ℤ) * (Nat.sqrt n : ℤ) -
        (Nat.sqrt n : ℤ) ^ 3 + (Nat.sqrt n : ℤ) := by
  set q := Nat.sqrt n with hq_def
  have hsub1 : 3 * n * q ≤ 3 * n * q ^ 2 :=
    Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_self q)
  have hsub2 : q ^ 3 ≤ 3 * n * q ^ 2 - 3 * n * q := by
    have := acycArcFormula_num_le (two_le_sqrt_of_four_le hn) (le_of_lt (sqrt_lt_of_four_le hn))
    rw [← hq_def] at this; omega
  have hcast := congrArg (Nat.cast (R := ℤ)) (six_mul_acycArcFormula hn)
  rw [Nat.cast_add, Nat.cast_sub hsub2, Nat.cast_sub hsub1] at hcast; simpa [hq_def] using hcast

private lemma sqrt_pred_cases {n : ℕ} (hn : 1 ≤ n) :
    Nat.sqrt n = Nat.sqrt (n - 1) ∨
      (Nat.sqrt n = Nat.sqrt (n - 1) + 1 ∧ n = (Nat.sqrt n) ^ 2) := by
  set q := Nat.sqrt n; set q' := Nat.sqrt (n - 1)
  have hle : q' ≤ q := Nat.sqrt_le_sqrt (Nat.sub_le n 1)
  have hlt : n - 1 < (q' + 1) * (q' + 1) := Nat.lt_succ_sqrt (n - 1)
  have hq_sq : q * q ≤ n := Nat.sqrt_le n
  have hq_le : q ≤ q' + 1 := by
    by_contra hgt; have : (q' + 1) * (q' + 1) < q * q := by nlinarith
    omega
  rcases eq_or_lt_of_le hle with h | h
  · exact Or.inl h.symm
  · refine Or.inr ⟨by omega, ?_⟩
    have : n ≤ (q' + 1) * (q' + 1) := by omega
    have hq : q = q' + 1 := by omega
    rw [sq]; nlinarith

private lemma sqrt_three_eq : Nat.sqrt 3 = 1 := by
  have := Nat.sqrt_le 3; have := Nat.lt_succ_sqrt 3; nlinarith

private lemma sqrt_four_eq : Nat.sqrt 4 = 2 := by
  have := Nat.sqrt_le 4; have := Nat.lt_succ_sqrt 4; nlinarith

private lemma six_mul_acycArcFormula_diff_bounds {n : ℕ} (hn : 5 ≤ n) :
    0 ≤ (6 * acycArcFormula n : ℤ) - (6 * acycArcFormula (n - 1) : ℤ) ∧
      (6 * acycArcFormula n : ℤ) - (6 * acycArcFormula (n - 1) : ℤ) ≤
        6 * ((Nat.sqrt n : ℤ) - 1) * ((n : ℤ) - 1) := by
  have h1 := six_mul_acycArcFormula_int (n := n) (by omega)
  have h2 := six_mul_acycArcFormula_int (n := n - 1) (by omega)
  have hq2 : (2 : ℤ) ≤ Nat.sqrt n := by exact_mod_cast two_le_sqrt_of_four_le (by omega)
  have hqn : (Nat.sqrt n : ℤ) < n := by exact_mod_cast sqrt_lt_of_four_le (by omega)
  rcases sqrt_pred_cases (by omega : 1 ≤ n) with hq | ⟨_, hnsq⟩
  · have hd : (6 * acycArcFormula n : ℤ) - 6 * acycArcFormula (n - 1) =
        3 * (Nat.sqrt n : ℤ) * ((Nat.sqrt n : ℤ) - 1) := by
      rw [h1, h2, ← hq, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [hd]; exact ⟨by nlinarith, by nlinarith⟩
  · have hd : (6 * acycArcFormula n : ℤ) - 6 * acycArcFormula (n - 1) =
        6 * ((Nat.sqrt n : ℤ) - 1) * ((n : ℤ) - 1) := by
      rw [h1, h2, show (Nat.sqrt (n - 1) : ℤ) = (Nat.sqrt n : ℤ) - 1 by omega,
        Nat.cast_sub (by omega : 1 ≤ n), show (n : ℤ) = (Nat.sqrt n : ℤ) ^ 2 by
          exact_mod_cast hnsq]; push_cast; ring
    rw [hd]; exact ⟨by nlinarith, le_rfl⟩

/-- Monotonicity of `acycArcFormula`: $f(n - 1) \le f(n)$ for every $n \ge 2$
(`main.tex:594–599`). -/
theorem acycArcFormula_pred_le (n : ℕ) (hn : 2 ≤ n) :
    acycArcFormula (n - 1) ≤ acycArcFormula n := by
  by_cases hn4 : n ≤ 4
  · interval_cases n <;> simp [acycArcFormula_def, sqrt_three_eq, sqrt_four_eq]
  · have := (six_mul_acycArcFormula_diff_bounds (n := n) (by omega)).1; omega

/-- Step-size bound $f(n) - f(n - 1) \le (\lfloor\sqrt{n}\rfloor - 1)(n - 1)$ for every $n \ge 2$
(`main.tex:594–600`). -/
theorem acycArcFormula_sub_pred_le (n : ℕ) (hn : 2 ≤ n) :
    acycArcFormula n - acycArcFormula (n - 1) ≤ (Nat.sqrt n - 1) * (n - 1) := by
  by_cases hn4 : n ≤ 4
  · interval_cases n <;> simp [acycArcFormula_def, sqrt_three_eq, sqrt_four_eq]
  · have hdiff := (six_mul_acycArcFormula_diff_bounds (n := n) (by omega)).2
    have hq1 : 1 ≤ Nat.sqrt n := by have := two_le_sqrt_of_four_le (by omega : 4 ≤ n); omega
    rw [← Nat.cast_le (α := ℤ), Nat.cast_sub (acycArcFormula_pred_le n hn), Nat.cast_mul,
      Nat.cast_sub hq1, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast at hdiff ⊢; linarith

private lemma isAcyclic_multiplicityQuiver_anti {n : ℕ} {μ₁ μ₂ : Fin n → Fin n → ℕ}
    (hle : ∀ u v, μ₁ u v ≤ μ₂ u v)
    (hacyc : @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ₂) _) :
    @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ₁) _ := by
  rw [TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero] at hacyc ⊢
  have hmap : ∀ {a b : MultiplicityQuiver μ₁} (p : Quiver.Path a b),
      ∃ q : @Quiver.Path (MultiplicityQuiver μ₂) _ (@id (MultiplicityQuiver μ₂) a)
        (@id (MultiplicityQuiver μ₂) b), q.length = p.length := fun p ↦ by
    induction p with
    | nil => exact ⟨Quiver.Path.nil, rfl⟩
    | @cons c b _ e ih =>
      obtain ⟨q', hq'⟩ := ih
      let c₂ : MultiplicityQuiver μ₂ := c; let b₂ : MultiplicityQuiver μ₂ := b
      exact ⟨q'.cons (⟨e.1, lt_of_lt_of_le e.2 (hle c b)⟩ : c₂ ⟶ b₂), by simp [hq']⟩
  intro a p; obtain ⟨q, hq⟩ := hmap p; rw [← hq]; exact hacyc q

private lemma exists_sub_mult_eq_card_aux {n : ℕ} :
    ∀ (k : ℕ) (μ : Fin n → Fin n → ℕ) (m : ℕ),
      quiverArcCount (MultiplicityQuiver μ) - m = k →
      m ≤ quiverArcCount (MultiplicityQuiver μ) →
      ∃ μ' : Fin n → Fin n → ℕ,
        (∀ u v, μ' u v ≤ μ u v) ∧ quiverArcCount (MultiplicityQuiver μ') = m := by
  intro k; induction k with
  | zero => intro μ m _ _; exact ⟨μ, fun _ _ ↦ le_rfl, by omega⟩
  | succ k ih =>
    intro μ m hdiff hm
    obtain ⟨u₀, v₀, huv⟩ : ∃ u v : Fin n, 0 < μ u v := by
      by_contra hno; push Not at hno
      exact absurd (show quiverArcCount (MultiplicityQuiver μ) = 0 by
        rw [quiverArcCount_multiplicityQuiver]
        exact sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (hno u v))
        (by omega)
    let μ₁ : Fin n → Fin n → ℕ := fun u v ↦ if u = u₀ ∧ v = v₀ then μ u v - 1 else μ u v
    have hle1 : ∀ u v, μ₁ u v ≤ μ u v := fun u v ↦ by dsimp only [μ₁]; split_ifs <;> omega
    have hcount1 : quiverArcCount (MultiplicityQuiver μ₁) + 1 =
        quiverArcCount (MultiplicityQuiver μ) := by
      rw [quiverArcCount_multiplicityQuiver, quiverArcCount_multiplicityQuiver,
        show (1 : ℕ) = ∑ u : Fin n, if u = u₀ then 1 else 0 by simp, ← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u = u₀
      · subst hu; simp only [↓reduceIte]
        have hs : ∑ v ∈ univ.erase v₀, μ₁ u v = ∑ v ∈ univ.erase v₀, μ u v :=
          sum_congr rfl fun v hv ↦ by simp [μ₁, (mem_erase.mp hv).1]
        rw [← add_sum_erase _ (fun v ↦ μ₁ u v) (mem_univ v₀),
          ← add_sum_erase _ (fun v ↦ μ u v) (mem_univ v₀), hs]
        dsimp only [μ₁]; simp only [and_self, ↓reduceIte]; omega
      · simp only [hu, ↓reduceIte, add_zero]; exact sum_congr rfl fun v _ ↦ by simp [μ₁, hu]
    obtain ⟨μ', hle', hcnt'⟩ := ih μ₁ m (by omega) (by omega)
    exact ⟨μ', fun u v ↦ (hle' u v).trans (hle1 u v), hcnt'⟩

/-- Sub-multigraph trimming (`main.tex:602`): any directed multigraph with at least $m$ arcs
contains a sub-multigraph with exactly $m$ arcs, no larger maximum directed cut, and preserving
acyclicity. -/
theorem exists_sub_mult_eq_card {n : ℕ} (μ : Fin n → Fin n → ℕ) {m : ℕ}
    (hm : m ≤ quiverArcCount (MultiplicityQuiver μ)) :
    ∃ μ' : Fin n → Fin n → ℕ,
      (∀ u v, μ' u v ≤ μ u v) ∧
      quiverArcCount (MultiplicityQuiver μ') = m ∧
      quiverMac (MultiplicityQuiver μ') ≤ quiverMac (MultiplicityQuiver μ) ∧
      (@TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ →
        @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ') _) := by
  obtain ⟨μ', hle, hcnt⟩ :=
    exists_sub_mult_eq_card_aux (quiverArcCount (MultiplicityQuiver μ) - m) μ m rfl hm
  exact ⟨μ', hle, hcnt, quiverMac_mono_le hle, isAcyclic_multiplicityQuiver_anti hle⟩

private lemma exists_n_ge_four_le_acycArcFormula (m : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ m ≤ acycArcFormula n := by
  let q := m + 4; have h4le : 4 ≤ q ^ 2 := by rw [sq]; nlinarith [show 4 ≤ q by omega]
  refine ⟨q ^ 2, h4le, ?_⟩
  have h6 := six_mul_acycArcFormula_int (n := q ^ 2) h4le
  rw [show Nat.sqrt (q ^ 2) = q by rw [sq]; exact Nat.sqrt_eq q] at h6
  have hge : (6 * m : ℤ) ≤ 6 * acycArcFormula (q ^ 2) := by
    rw [h6]; push_cast
    nlinarith [sq_nonneg ((q : ℤ) - 4), show (4 : ℤ) ≤ q by omega, show (m : ℤ) ≤ q by omega]
  omega

private lemma sq_lt_144_mul_of_pred_lt {n m : ℕ} (hm : 1 ≤ m)
    (hpred : acycArcFormula (n - 1) < m) : n ^ 2 < 144 * m := by
  by_cases hn10 : n < 10
  · nlinarith
  · set n' := n - 1; set q' := Nat.sqrt n'
    have hq'3 : (3 : ℤ) ≤ q' := by exact_mod_cast (Nat.le_sqrt).mpr (by omega : 3 * 3 ≤ n')
    have hq'sq : (q' : ℤ) ^ 2 ≤ n' := by rw [sq]; exact_mod_cast Nat.sqrt_le n'
    have hlt : n' < (q' + 1) * (q' + 1) := Nat.lt_succ_sqrt n'
    have hn_le : (n : ℤ) ≤ (q' + 1 : ℤ) ^ 2 := by
      rw [sq]; exact_mod_cast (by omega : n ≤ (q' + 1) * (q' + 1))
    have h6 := six_mul_acycArcFormula_int (n := n') (by omega)
    have hstep : (q' + 1 : ℤ) ^ 4 < 24 * (acycArcFormula n' : ℤ) := by
      have h1 : 12 * (q' : ℤ) ^ 4 - 16 * (q' : ℤ) ^ 3 + 4 * (q' : ℤ) ≤
          24 * (acycArcFormula n' : ℤ) := by
        nlinarith [mul_le_mul_of_nonneg_right hq'sq (show (0 : ℤ) ≤ q' * (q' - 1) by nlinarith)]
      have h2 : (12 * (q' : ℤ) ^ 4 - 16 * (q' : ℤ) ^ 3 + 4 * (q' : ℤ)) - (q' + 1 : ℤ) ^ 4 =
          (q' : ℤ) ^ 2 * (11 * (q' : ℤ) ^ 2 - 20 * (q' : ℤ) - 6) - 1 := by ring
      nlinarith [show (33 : ℤ) ≤ 11 * (q' : ℤ) ^ 2 - 20 * (q' : ℤ) - 6 by nlinarith]
    have : (acycArcFormula n' : ℤ) + 1 ≤ m := by exact_mod_cast hpred
    exact_mod_cast (show (n : ℤ) ^ 2 < 144 * m by nlinarith)

/-- **Theorem 3.1** (, `main.tex:522–641`): there exists a constant $k_1 > 0$
such that for every integer $m \ge 1$ there exists an acyclic directed multigraph with $m$ arcs
whose maximum directed cut has size at most $m / 4 + k_1 m^{3/4}$. -/
theorem exists_acyclic_multigraph_mac_le :
    ∃ k₁ : ℝ, 0 < k₁ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ (n : ℕ) (μ : Fin n → Fin n → ℕ),
        @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ ∧
        quiverArcCount (MultiplicityQuiver μ) = m ∧
        (quiverMac (MultiplicityQuiver μ) : ℝ) ≤ (m : ℝ) / 4 + k₁ * (m : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  refine ⟨35 / 2, by norm_num, fun m hm ↦ ?_⟩
  have hex := exists_n_ge_four_le_acycArcFormula m
  let n := Nat.find hex; obtain ⟨hn4, hm_le⟩ := Nat.find_spec hex
  have hpred : acycArcFormula (n - 1) < m := by
    by_cases hn4_eq : n = 4
    · rw [hn4_eq]; change acycArcFormula 3 < m
      rwa [show acycArcFormula 3 = 0 by simp [acycArcFormula_def, sqrt_three_eq]]
    · have hnot := Nat.find_min hex (show n - 1 < n by omega)
      by_contra hle; exact hnot ⟨by omega, by omega⟩
  obtain ⟨μ, -, hμ_cnt, hμ_mac, hμ_acyc⟩ :=
    exists_sub_mult_eq_card (acycMult n) (quiverArcCount_acycMult n hn4 ▸ hm_le)
  refine ⟨n, μ, hμ_acyc (isAcyclic_multiplicityQuiver_acycMult n), hμ_cnt, ?_⟩
  set q := Nat.sqrt n; have hqsq : q * q ≤ n := Nat.sqrt_le n
  have h8 : 8 * quiverMac (MultiplicityQuiver μ) ≤ n * q ^ 2 :=
    (Nat.mul_le_mul_left 8 hμ_mac).trans (eight_mul_quiverMac_acycMult_le n hn4)
  have hf_le : acycArcFormula n ≤ m + n * q := by
    have hstep : acycArcFormula n - acycArcFormula (n - 1) ≤ (q - 1) * (n - 1) :=
      acycArcFormula_sub_pred_le n (by omega)
    have : (q - 1) * (n - 1) ≤ n * q :=
      (Nat.mul_le_mul (Nat.sub_le q 1) (Nat.sub_le n 1)).trans_eq (Nat.mul_comm q n)
    omega
  have h24 : (24 * quiverMac (MultiplicityQuiver μ) : ℤ) ≤
      6 * (m : ℤ) + 10 * ((n * q : ℕ) : ℤ) := by
    have h6n := six_mul_acycArcFormula_int hn4
    have h8z : (8 * quiverMac (MultiplicityQuiver μ) : ℤ) ≤ n * (q : ℤ) ^ 2 := by exact_mod_cast h8
    have hq3 : (q : ℤ) ^ 3 ≤ n * (q : ℤ) := by
      nlinarith [show (q : ℤ) ^ 2 ≤ n by rw [sq]; exact_mod_cast hqsq]
    have hfz : (acycArcFormula n : ℤ) ≤ m + n * (q : ℤ) := by exact_mod_cast hf_le
    have hq0 : (0 : ℤ) ≤ q := Nat.cast_nonneg q; push_cast at h6n ⊢; linarith
  have hnq_bound : ((n * q : ℕ) : ℝ) ≤ 42 * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow_nat : (n * q) ^ 4 ≤ 42 ^ 4 * m ^ 3 := calc
      (n * q) ^ 4 = n ^ 4 * (q * q) ^ 2 := by ring
      _ ≤ n ^ 4 * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqsq 2)
      _ = (n ^ 2) ^ 3 := by ring
      _ ≤ (144 * m) ^ 3 := Nat.pow_le_pow_left (sq_lt_144_mul_of_pred_lt hm hpred).le 3
      _ ≤ 42 ^ 4 * m ^ 3 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hr : (42 * (m : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (42 : ℝ) ^ 4 * (m : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul (Nat.cast_nonneg m)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
      (hr ▸ by exact_mod_cast hpow_nat)
  linarith [show 24 * (quiverMac (MultiplicityQuiver μ) : ℝ) ≤
    6 * (m : ℝ) + 10 * ((n * q : ℕ) : ℝ) from by exact_mod_cast h24]

private lemma hMu_le_quiverMac {m n : ℕ} (μ : Fin n → Fin n → ℕ)
    (hacyc : @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _)
    (hcnt : quiverArcCount (MultiplicityQuiver μ) = m) :
    hMu m ≤ quiverMac (MultiplicityQuiver μ) := by
  rw [hMu_def]; exact csSup_le ⟨0, fun _ _ _ _ ↦ Nat.zero_le _⟩ fun _ hk ↦ hk n μ hacyc hcnt

/-- The defining set of `hMu m` is bounded above for every $m \ge 1$. -/
theorem hMu_bddAbove (m : ℕ) (hm : 1 ≤ m) :
    BddAbove {k : ℕ | ∀ (n : ℕ) (μ : Fin n → Fin n → ℕ),
      @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ →
        quiverArcCount (MultiplicityQuiver μ) = m → k ≤ quiverMac (MultiplicityQuiver μ)} := by
  obtain ⟨_, _, hmain⟩ := exists_acyclic_multigraph_mac_le
  obtain ⟨n, μ, hacyc, hcnt, -⟩ := hmain m hm
  exact ⟨quiverMac (MultiplicityQuiver μ), fun _ hk ↦ hk n μ hacyc hcnt⟩

/-- Extremal form of **Theorem 3.1** (`main.tex:514, 522–641`):
$h_\mu(m) \le m / 4 + k_1 m^{3/4}$ for all $m \ge 1$. -/
theorem hMu_le_quarter_add_rpow :
    ∃ k₁ : ℝ, 0 < k₁ ∧ ∀ m : ℕ, 1 ≤ m →
      (hMu m : ℝ) ≤ (m : ℝ) / 4 + k₁ * (m : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨k₁, hk₁, hmain⟩ := exists_acyclic_multigraph_mac_le
  exact ⟨k₁, hk₁, fun m hm ↦ let ⟨_, μ, ha, hc, hb⟩ := hmain m hm
    (Nat.cast_le.mpr (hMu_le_quiverMac μ ha hc)).trans hb⟩

/-! ### Comparison $h_\omega(m) \le h_\mu(m)$, Normalized Ratio Monotonicity, and Corollary 3.2 -/

private lemma singleArc_witness {w : ℝ} (hw : 1 ≤ w) :
    ∃ (D : Digraph (Fin 2)) (wt : Fin 2 → Fin 2 → ℝ), D.IsAcyclic ∧ InWeightClassOmega D wt w := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩; let wt : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ w
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_iff.mpr fun v hv ↦ by
    have hlt : ∀ {a b : Fin 2}, Relation.TransGen D.Adj a b → a < b := fun h ↦ by
      induction h with
      | single hab => rw [hab.1, hab.2]; decide
      | tail _ hbc ih => exact ih.trans (by rw [hbc.1, hbc.2]; decide)
    exact lt_irrefl v (hlt hv)
  refine ⟨D, wt, hacyc, inWeightClassOmega_iff.mpr
    ⟨hacyc.isLoopless, isGeOneArcWeight_iff.mpr fun _ _ _ ↦ hw, ?_⟩⟩
  classical
  rw [totalWeight_eq_sum]; simp [Fin.sum_univ_two, D, wt]

/-- The defining set of `hOmega w` is bounded above for every $w \ge 1$, witnessed by a single arc
of weight $w$ on two vertices. -/
theorem hOmega_bddAbove {w : ℝ} (hw : 1 ≤ w) :
    BddAbove {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (wt : Fin n → Fin n → ℝ),
      D.IsAcyclic → InWeightClassOmega D wt w → g ≤ mac D wt} :=
  let ⟨D₀, wt₀, hacyc, hω⟩ := singleArc_witness hw
  ⟨mac D₀ wt₀, fun _ hg ↦ hg 2 D₀ wt₀ hacyc hω⟩

private lemma hOmega_le_mac {w : ℝ} {n : ℕ} {D : Digraph (Fin n)} {wt : Fin n → Fin n → ℝ}
    (hacyc : D.IsAcyclic) (hω : InWeightClassOmega D wt w) : hOmega w ≤ mac D wt := by
  rw [hOmega_def]; exact csSup_le ⟨0, fun _ _ _ _ _ ↦ mac_nonneg _ _⟩ fun _ hg ↦ hg n D wt hacyc hω

private lemma hOmega_le_self {w : ℝ} (hw : 1 ≤ w) : hOmega w ≤ w := by
  obtain ⟨_, _, hacyc, hω⟩ := singleArc_witness hw; have hω' := inWeightClassOmega_iff.mp hω
  exact (hOmega_le_mac hacyc hω).trans
    ((mac_le_totalWeight hω'.2.1.isNonnegArcWeight).trans hω'.2.2.le)

/-- Comparison $h_\omega(m) \le h_\mu(m)$ for every integer $m \ge 1$ (`main.tex:211, 514`):
every acyclic directed multigraph with $m$ arcs induces a weighted acyclic digraph in
$\mathcal{D}_\omega(m)$ with the same maximum directed cut value. -/
theorem hOmega_nat_le_hMu {m : ℕ} (hm : 1 ≤ m) : hOmega (m : ℝ) ≤ (hMu m : ℝ) := by
  have hnot : hMu m + 1 ∉ {k : ℕ | ∀ (n : ℕ) (μ : Fin n → Fin n → ℕ),
      @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ →
        quiverArcCount (MultiplicityQuiver μ) = m → k ≤ quiverMac (MultiplicityQuiver μ)} :=
    fun hmem ↦ by have hle := le_csSup (hMu_bddAbove m hm) hmem; rw [← hMu_def] at hle; omega
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨n, μ, hacyc, hcnt, hlt⟩ := hnot
  let D : Digraph (Fin n) := ⟨fun u v ↦ 0 < μ u v⟩; let wt : Fin n → Fin n → ℝ := fun u v ↦ μ u v
  have hD_acyc : D.IsAcyclic := Digraph.isAcyclic_iff.mpr fun v hv ↦ by
    rw [TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos] at hacyc
    have hp : ∀ {a b : MultiplicityQuiver μ}, Relation.TransGen D.Adj a b →
        ∃ p : Quiver.Path a b, 0 < p.length := fun h ↦ by
      induction h with
      | @single b' hab =>
        exact ⟨Quiver.Path.nil.cons (⟨0, hab⟩ : _ ⟶ (b' : MultiplicityQuiver μ)), by simp⟩
      | @tail c b _ hbc ih =>
        exact ⟨ih.choose.cons (⟨0, hbc⟩ : (c : MultiplicityQuiver μ) ⟶ _), by simp⟩
    exact hacyc (hp (a := (v : MultiplicityQuiver μ)) hv).choose
      (hp (a := (v : MultiplicityQuiver μ)) hv).choose_spec
  have hterm : ∀ u v : Fin n, (if D.Adj u v then wt u v else 0) = (μ u v : ℝ) := fun u v ↦ by
    by_cases h : 0 < μ u v <;> [simp [D, wt, h]; simp [D, wt, show μ u v = 0 by omega]]
  have hω : InWeightClassOmega D wt (m : ℝ) := by
    refine inWeightClassOmega_iff.mpr ⟨hD_acyc.isLoopless, isGeOneArcWeight_iff.mpr fun _ _ h ↦
      by dsimp [wt]; exact_mod_cast Nat.succ_le_of_lt h, ?_⟩
    classical
    rw [totalWeight_eq_sum]; simp_rw [hterm]
    rw [← hcnt, quiverArcCount_multiplicityQuiver]; push_cast; rfl
  have hmac : mac D wt ≤ (quiverMac (MultiplicityQuiver μ) : ℝ) := mac_le_iff.mpr fun X ↦ by
    classical
    let e : Fin n ≃ MultiplicityQuiver μ := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcut : dicutWeight D wt X Xᶜ = (quiverDicutSize (X.map e.toEmbedding)
        (X.map e.toEmbedding)ᶜ : ℝ) := by
      rw [dicutWeight_eq_sum, quiverDicutSize_multiplicityQuiver_eq]; push_cast
      exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hterm u v
    exact hcut ▸ Nat.cast_le.mpr (quiverDicutSize_compl_le_quiverMac _)
  exact (hOmega_le_mac hD_acyc hω).trans (hmac.trans (by exact_mod_cast Nat.le_of_lt_succ hlt))

private lemma totalWeight_scale {V : Type*} [Fintype V] (D : Digraph V) (w : V → V → ℝ) (c : ℝ) :
    totalWeight D (fun u v ↦ c * w u v) = c * totalWeight D w := by
  classical
  rw [totalWeight_eq_sum, totalWeight_eq_sum, mul_sum]
  exact sum_congr rfl fun u _ ↦ by rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- Uniform arc-weight scaling shows that the normalized ratio $w \mapsto h_\omega(w) / w$ is
non-increasing on $[1, \infty)$. -/
theorem hOmega_div_antitone {w₁ w₂ : ℝ} (hw₁ : 1 ≤ w₁) (hw₁₂ : w₁ ≤ w₂) :
    hOmega w₂ / w₂ ≤ hOmega w₁ / w₁ := by
  have hw₁_pos : 0 < w₁ := zero_lt_one.trans_le hw₁; have hw₂_pos := hw₁_pos.trans_le hw₁₂
  let c : ℝ := w₂ / w₁; have hc1 : 1 ≤ c := (one_le_div hw₁_pos).mpr hw₁₂
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hle : hOmega w₂ ≤ c * hOmega w₁ := by
    rw [hOmega_def]
    refine csSup_le ⟨0, fun _ _ _ _ _ ↦ mac_nonneg _ _⟩ fun g hg ↦ (div_le_iff₀' hc_pos).mp ?_
    rw [hOmega_def]
    refine le_csSup (hOmega_bddAbove hw₁) fun n D wt hacyc hω ↦ ?_
    obtain ⟨hloop, hge1, htot⟩ := inWeightClassOmega_iff.mp hω
    let wt' : Fin n → Fin n → ℝ := fun u v ↦ c * wt u v
    have hω' : InWeightClassOmega D wt' w₂ := inWeightClassOmega_iff.mpr ⟨hloop,
      isGeOneArcWeight_iff.mpr fun _ _ h ↦ one_le_mul_of_one_le_of_one_le hc1
        (isGeOneArcWeight_iff.mp hge1 h),
      by rw [totalWeight_scale, htot]; exact div_mul_cancel₀ w₂ hw₁_pos.ne'⟩
    have h1 := hg n D wt' hacyc hω'; rw [mac_scale D wt hc_pos.le] at h1
    exact (div_le_iff₀' hc_pos).mpr h1
  rw [div_le_div_iff₀ hw₂_pos hw₁_pos]
  linarith [mul_le_mul_of_nonneg_right hle hw₁_pos.le,
    show (c * hOmega w₁) * w₁ = hOmega w₁ * w₂ by dsimp only [c]; field_simp [hw₁_pos.ne']]

/-- **Corollary 3.2** (`main.tex:642–645`): there exists a constant $C > 0$ such that
$h_\omega(w) \le w / 4 + C w^{3/4}$ for all $w \ge 1$. -/
theorem hOmega_le_quarter_add_rpow : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w →
    hOmega w ≤ w / 4 + C * w ^ (3 / 4 : ℝ) := by
  obtain ⟨k₁, hk₁, hmu⟩ := hMu_le_quarter_add_rpow
  refine ⟨(2 : ℝ) ^ (1 / 4 : ℝ) * k₁, by positivity, fun w hw ↦ ?_⟩
  let m : ℕ := ⌊w⌋₊; have hm1 : 1 ≤ m := Nat.floor_pos.mpr hw
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans_le (Nat.one_le_cast.mpr hm1)
  have hw_pos : 0 < w := zero_lt_one.trans_le hw
  have h1 := (div_le_iff₀ hw_pos).mp
    ((hOmega_div_antitone (Nat.one_le_cast.mpr hm1) (Nat.floor_le hw_pos.le)).trans
      (div_le_div_of_nonneg_right ((hOmega_nat_le_hMu hm1).trans (hmu m hm1)) hm_pos.le))
  have hdiv : w * (m : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ) := by
    refine (div_le_iff₀ hm_pos).mpr
      (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_)
    have hl : (w * (m : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = w ^ 4 * (m : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le]; norm_num
    have hr : ((2 : ℝ) ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ) * (m : ℝ)) ^ 4 =
        2 * (m : ℝ) ^ 4 * w ^ 3 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (w ^ _) 4,
        ← Real.rpow_mul hw_pos.le]; norm_num; ring
    rw [hl, hr, show w ^ 4 * (m : ℝ) ^ 3 = w * (w ^ 3 * (m : ℝ) ^ 3) by ring,
      show 2 * (m : ℝ) ^ 4 * w ^ 3 = (2 * (m : ℝ)) * (w ^ 3 * (m : ℝ) ^ 3) by ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Nat.lt_floor_add_one w, (Nat.one_le_cast (α := ℝ)).mpr hm1]) (by positivity)
  linarith [h1, mul_le_mul_of_nonneg_left hdiv hk₁.le,
    show ((m : ℝ) / 4 + k₁ * (m : ℝ) ^ (3 / 4 : ℝ)) / (m : ℝ) * w =
      w / 4 + k₁ * (w * (m : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ)) by field_simp [hm_pos.ne']]

/-! ### Non-monotonicity of $h_\omega$ (`main.tex:642` Erratum Witness) -/

/-- Exact value $h_\omega(3/2) = 3/2$: any weighted digraph in $\mathcal{D}_\omega(3/2)$ has
at most one arc (since every arc has weight at least $1$), hence has exactly one arc of weight
$3/2$ and maximum directed cut weight $3/2$. -/
theorem hOmega_three_halves : hOmega (3 / 2 : ℝ) = 3 / 2 := by
  refine le_antisymm (hOmega_le_self (by norm_num)) ?_
  rw [hOmega_def]; refine le_csSup (hOmega_bddAbove (by norm_num)) fun n D wt _ hω ↦ ?_
  classical
  obtain ⟨hloop, hge1, htot_eq⟩ := inWeightClassOmega_iff.mp hω
  have hnonneg := isNonnegArcWeight_iff.mp hge1.isNonnegArcWeight
  let f : Fin n × Fin n → ℝ := fun p ↦ if D.Adj p.1 p.2 then wt p.1 p.2 else 0
  have htot : ∑ p : Fin n × Fin n, f p = totalWeight D wt := by
    rw [totalWeight_eq_sum, Fintype.sum_prod_type]
  obtain ⟨u₀, v₀, hadj₀⟩ : ∃ u v : Fin n, D.Adj u v := by
    by_contra hno; push Not at hno
    exact absurd (show totalWeight D wt = 0 by
      rw [totalWeight_eq_sum]; exact sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ by simp [hno u v])
      (by linarith)
  have hunique : ∀ u v : Fin n, D.Adj u v → u = u₀ ∧ v = v₀ := fun u v hadj ↦ by
    by_contra hne
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ {(u, v), (u₀, v₀)})
      fun p _ _ ↦ by dsimp only [f]; split_ifs with h <;> [exact hnonneg h; exact le_rfl]
    rw [Finset.sum_pair (fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)] at hs
    linarith [hs, show 1 ≤ f (u, v) by simp [f, hadj, isGeOneArcWeight_iff.mp hge1 hadj],
      show 1 ≤ f (u₀, v₀) by simp [f, hadj₀, isGeOneArcWeight_iff.mp hge1 hadj₀]]
  have hwt_eq : wt u₀ v₀ = 3 / 2 := by
    have : totalWeight D wt = wt u₀ v₀ := by
      rw [← htot, Finset.sum_eq_single (u₀, v₀) (fun p _ hne ↦ by
        simp [f, show ¬ D.Adj p.1 p.2 from fun h ↦
          hne (Prod.ext (hunique _ _ h).1 (hunique _ _ h).2)]) (fun h ↦ absurd (mem_univ _) h)]
      simp [f, hadj₀]
    linarith
  refine le_trans ?_ (dicutWeight_compl_le_mac D wt {u₀})
  rw [dicutWeight_eq_sum, sum_singleton]
  have hs := Finset.single_le_sum (f := fun v : Fin n ↦ if D.Adj u₀ v then wt u₀ v else 0)
    (fun v _ ↦ by split_ifs with h <;> [exact hnonneg h; exact le_rfl])
    (show v₀ ∈ ({u₀}ᶜ : Finset (Fin n)) from
      mem_compl.mpr (by rw [mem_singleton]; exact fun h ↦ hloop u₀ (h ▸ hadj₀)))
  simpa [hadj₀, hwt_eq] using hs

/-- Upper bound $h_\omega(2) \le 1$, witnessed by the directed path $0 \to 1 \to 2$ on three
vertices with unit arc weights; combined with `hOmega_three_halves`, this shows that $h_\omega$
is not non-decreasing on $[1, \infty)$ (`main.tex:642`). -/
theorem hOmega_two_le_one : hOmega 2 ≤ 1 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  let wt : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_iff.mpr fun v hv ↦ by
    have hlt : ∀ {a b : Fin 3}, Relation.TransGen D.Adj a b → a < b := fun h ↦ by
      induction h with
      | single hab => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ hbc ih => exact ih.trans (by rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    exact lt_irrefl v (hlt hv)
  have hω : InWeightClassOmega D wt 2 := by
    refine inWeightClassOmega_iff.mpr
      ⟨hacyc.isLoopless, isGeOneArcWeight_iff.mpr fun _ _ _ ↦ le_rfl, ?_⟩
    classical
    rw [totalWeight_eq_sum]; simp only [Fin.sum_univ_three, D, wt]; simp; norm_num
  have hmac : mac D wt ≤ 1 := mac_le_iff.mpr fun X ↦ by
    classical
    rw [dicutWeight_eq_sum]; let u₀ : Fin 3 := if (1 : Fin 3) ∈ X then 1 else 0
    have hinner : ∀ u ∈ X, (∑ v ∈ Xᶜ, if D.Adj u v then wt u v else 0) ≤
        if u = u₀ then (1 : ℝ) else 0 := fun u hu ↦ by
      by_cases hu0 : u = u₀ <;> simp only [hu0, ↓reduceIte]
      · refine (sum_le_univ_sum_of_nonneg fun v ↦ by split_ifs <;> norm_num).trans ?_
        subst hu0; by_cases h1 : (1 : Fin 3) ∈ X <;> simp [u₀, h1, D, wt]
      · exact (sum_eq_zero fun (v : Fin 3) hv ↦ by
          have hv1 : (1 : Fin 3) ∈ X → v ≠ 1 := fun h1 h ↦ (mem_compl.mp hv) (h ▸ h1)
          by_cases h1 : (1 : Fin 3) ∈ X <;> fin_cases u <;> simp_all [u₀, D]).le
    exact (sum_le_sum hinner).trans
      ((sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num).trans_eq (by simp))
  exact (hOmega_le_mac hacyc hω).trans hmac

/-- Direct disproof of monotonicity of $h_\omega$ on $[1, \infty)$ (`main.tex:211, 642`). -/
theorem not_monotoneOn_hOmega : ¬ MonotoneOn hOmega (Set.Ici (1 : ℝ)) := by
  intro hmono
  have hle := hmono (by norm_num : (3 / 2 : ℝ) ∈ Set.Ici 1)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)
  linarith [hOmega_three_halves, hOmega_two_le_one]

/-- Normalization of nonnegatively weighted acyclic digraphs into $\mathcal{D}_\omega$
(`main.tex:209`): deleting zero-weight arcs and dividing all weights by $\min(m_{\min}, 1)$ (where
$m_{\min}$ is the minimum positive arc weight, or taking `⊥` if no positive-weight arc exists)
produces an acyclic digraph $D' \in \mathcal{D}_\omega(W')$ with $W' \ge w(D)$ having the exact
same maximum directed cuts. -/
theorem exists_inWeightClassOmega_scale_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : V → V → ℝ} (hacyc : D.IsAcyclic) (hw : IsNonnegArcWeight D w) :
    ∃ (D' : Digraph V) (w' : V → V → ℝ) (W' c : ℝ),
      D'.IsAcyclic ∧ D' ≤ D ∧ InWeightClassOmega D' w' W' ∧ totalWeight D w ≤ W' ∧
        0 < c ∧ c ≤ 1 ∧
        (∀ X : Finset V, dicutWeight D' w' X Xᶜ = dicutWeight D w X Xᶜ / c) ∧
        mac D' w' = mac D w / c ∧
        (∀ X : Finset V, dicutWeight D' w' X Xᶜ = mac D' w' ↔ dicutWeight D w X Xᶜ = mac D w) := by
  classical
  let S : Finset (V × V) := univ.filter fun p ↦ D.Adj p.1 p.2 ∧ 0 < w p.1 p.2
  by_cases hS : S.Nonempty
  · let m : ℝ := S.inf' hS fun p ↦ w p.1 p.2
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).mpr fun p hp ↦ (mem_filter.mp hp).2.2
    let c : ℝ := min m 1
    have hc_pos : 0 < c := lt_min hm_pos zero_lt_one
    have hc1 : c ≤ 1 := min_le_right m 1
    let D' : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ 0 < w u v⟩
    let w' : V → V → ℝ := fun u v ↦ w u v / c
    have hD'_le : D' ≤ D := fun _ _ h ↦ h.1
    have hD'_acyc : D'.IsAcyclic := hacyc.anti hD'_le
    have hge1 : IsGeOneArcWeight D' w' := isGeOneArcWeight_iff.mpr fun u v huv ↦ by
      have hp : (u, v) ∈ S := mem_filter.mpr ⟨mem_univ _, huv⟩
      exact (one_le_div hc_pos).mpr ((min_le_left m 1).trans (Finset.inf'_le _ hp))
    have hterm : ∀ u v : V, (if D'.Adj u v then w' u v else 0) =
        (if D.Adj u v then w u v else 0) / c := fun u v ↦ by
      by_cases hD : D.Adj u v
      · have h0 : 0 ≤ w u v := isNonnegArcWeight_iff.mp hw hD
        rcases h0.eq_or_lt with hw0 | hw_pos
        · simp [D', w', hD, ← hw0]
        · simp [D', w', hD, hw_pos]
      · simp [D', w', hD]
    have htot' : totalWeight D' w' = totalWeight D w / c := by
      rw [totalWeight_eq_sum, totalWeight_eq_sum]
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      simpa only [div_eq_mul_inv] using hterm u v
    have hcut' : ∀ X : Finset V, dicutWeight D' w' X Xᶜ = dicutWeight D w X Xᶜ / c := fun X ↦ by
      rw [dicutWeight_eq_sum, dicutWeight_eq_sum]
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      simpa only [div_eq_mul_inv] using hterm u v
    have hmac' : mac D' w' = mac D w / c := by
      obtain ⟨X₁, hX₁⟩ := exists_finset_dicutWeight_eq_mac D' w'
      obtain ⟨X₂, hX₂⟩ := exists_finset_dicutWeight_eq_mac D w
      refine le_antisymm ?_ ?_
      · rw [← hX₁, hcut']; exact div_le_div_of_nonneg_right (dicutWeight_compl_le_mac D w X₁)
          hc_pos.le
      · rw [← hX₂, ← hcut']
        exact dicutWeight_compl_le_mac D' w' X₂
    have hW_le : totalWeight D w ≤ totalWeight D' w' := by
      rw [htot']
      exact (le_div_iff₀ hc_pos).mpr (mul_le_of_le_one_right (totalWeight_nonneg hw) hc1)
    exact ⟨D', w', totalWeight D' w', c, hD'_acyc, hD'_le,
      inWeightClassOmega_iff.mpr ⟨hD'_acyc.isLoopless, hge1, rfl⟩, hW_le, hc_pos, hc1, hcut', hmac',
      fun X ↦ by rw [hcut', hmac', div_left_inj₀ hc_pos.ne']⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : ∀ u v : V, D.Adj u v → w u v = 0 := fun u v huv ↦ by
      have hn : ¬ (D.Adj u v ∧ 0 < w u v) := fun h ↦ by
        have : (u, v) ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
        simp [hS] at this
      exact le_antisymm (not_lt.mp fun hpos ↦ hn ⟨huv, hpos⟩) (isNonnegArcWeight_iff.mp hw huv)
    have htot0 : totalWeight D w = 0 := by
      rw [totalWeight_eq_sum]; exact sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ by
        split_ifs with h <;> [exact hzero u v h; rfl]
    have hcut0 : ∀ X : Finset V, dicutWeight D w X Xᶜ = 0 := fun X ↦ by
      rw [dicutWeight_eq_sum]; exact sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ by
        split_ifs with h <;> [exact hzero u v h; rfl]
    have hmac0 : mac D w = 0 := by
      refine le_antisymm (mac_le_iff.mpr fun X ↦ (hcut0 X).le) (mac_nonneg D w)
    exact ⟨⊥, fun _ _ ↦ 0, 0, 1, Digraph.isAcyclic_bot, bot_le,
      inWeightClassOmega_iff.mpr ⟨Digraph.isLoopless_bot,
        isGeOneArcWeight_iff.mpr fun _ _ h ↦ False.elim h, totalWeight_bot _⟩,
      htot0.le, zero_lt_one, le_rfl, fun X ↦ by rw [dicutWeight_bot, hcut0 X, zero_div],
      by rw [mac_bot, hmac0, zero_div], fun X ↦ by rw [dicutWeight_bot, mac_bot, hcut0 X, hmac0]⟩

end Papers.arxiv_2304_10202
