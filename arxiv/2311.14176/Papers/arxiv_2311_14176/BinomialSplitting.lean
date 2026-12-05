module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14176.Concentration

import Mathlib.Data.Finset.Powerset

/-!
# Dual Binomial Splitting Particle System, Reversibility, and Intertwining

Formalizes the first half of Section 7 (`sec:mixing-bin`, `main.tex` lines 896–964) of Federico
Sau, *Concentration and local smoothness of the averaging process* (`arXiv:2311.14176`): the
$k$-particle binomial splitting configuration space $\Omega_{N, k}$ on $\mathbb{T}^d_N$, single-edge
binomial-splitting updates, generator rate matrix, continuous-time transition semigroup
$(P_t^k)_{t \ge 0}$, reversibility with respect to $\mu_{k, \pi} = \mathrm{Multinomial}(k, \pi)$,
the multinomial intertwining identity $\mu_{k, \xi} P_t^k = \mathbb{E}[\mu_{k, \eta_t^\xi}]$
(`eq:intertwining-rel`), and the $L^2(\pi)$ upper-bound comparison
$d_k(t) \le \sqrt{e k}\,\mathbb{E}[\|\eta_t(0, \cdot)/\pi - 1\|_2^2]^{1/2}$ (`main.tex` line 962).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».BinSplitConfig`, `Papers.«arxiv-2311.14176».projBinSplit`,
  `Papers.«arxiv-2311.14176».multinomialDist`,
  `Papers.«arxiv-2311.14176».isProbDist_multinomialDist`: configuration space $\Omega_{N, k}$,
  labeled projection, and multinomial distribution $\mu_{k, \eta}$.
* `Papers.«arxiv-2311.14176».edgeBinSplitMatrix`, `Papers.«arxiv-2311.14176».sym2BinSplitMatrix`,
  `Papers.«arxiv-2311.14176».binSplitRate`, `Papers.«arxiv-2311.14176».binSplitTransition`,
  `Papers.«arxiv-2311.14176».isReversibleMeasure_binSplitTransition`,
  `Papers.«arxiv-2311.14176».isStationaryMeasure_binSplitTransition`: binomial-splitting edge
  updates, rate kernel, transition semigroup $P_t^k$, reversibility, and stationarity with respect
  to $\mu_{k, \pi}$ (`main.tex` line 909).
* `Papers.«arxiv-2311.14176».binSplitTransition_projBinSplit_eq_integral`,
  `Papers.«arxiv-2311.14176».vecMul_multinomialDist_binSplitTransition`: graphical projection and
  intertwining relation $\mu_{k, \xi} P_t^k = \mathbb{E}[\mu_{k, \eta_t^\xi}]$
  (`eq:intertwining-rel`, `main.tex` line 945).
* `Papers.«arxiv-2311.14176».binSplitTvDist`,
  `Papers.«arxiv-2311.14176».binSplitTvDist_le_sqrt_exp_mul_avgLpMoment`: worst-case total-variation
  distance $d_{N, k}(t)$ (`main.tex` line 917) and $L^2(\pi)$ upper bound (`main.tex` line 962).

## Source correspondence

* `main.tex` (`arXiv:2311.14176`), Section 7 (`sec:mixing-bin`,
  lines 896–964): `eq:intertwining-rel` and the product-measure $L^2(\pi)$ TV bound.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph Topology
open scoped BigOperators ENNReal Matrix

/-! ### 1. Configuration Space, Labeled Projection, and Multinomial Distribution -/

/-- Configuration space $\Omega_{N, k}$ of $k$ indistinguishable particles on the discrete torus
`Fin d → ZMod N`. -/
abbrev BinSplitConfig (d N k : ℕ) [NeZero N] : Type :=
  {ζ : (Fin d → ZMod N) → ℕ // ∑ x : Fin d → ZMod N, ζ x = k}

/-- Decidable equality on `BinSplitConfig d N k`. -/
scoped instance instDecidableEqBinSplitConfig (d N k : ℕ) [NeZero N] :
    DecidableEq (BinSplitConfig d N k) :=
  inferInstanceAs (DecidableEq {ζ : (Fin d → ZMod N) → ℕ // ∑ x : Fin d → ZMod N, ζ x = k})

/-- Finite-type structure on `BinSplitConfig d N k`. -/
scoped instance instFintypeBinSplitConfig (d N k : ℕ) [NeZero N] :
    Fintype (BinSplitConfig d N k) := by
  let e : BinSplitConfig d N k ≃
      {f : (Fin d → ZMod N) → Fin (k + 1) // ∑ x : Fin d → ZMod N, (f x : ℕ) = k} :=
    { toFun := fun ζ ↦ ⟨fun x ↦ ⟨ζ.1 x, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_eq ζ.2)⟩,
        ζ.2⟩
      invFun := fun g ↦ ⟨fun x ↦ (g.1 x : ℕ), g.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl) }
  exact Fintype.ofEquiv _ e.symm

/-- Empirical configuration projection removing particle labels from a $k$-tuple
`x : Fin k → (Fin d → ZMod N)`. -/
def projBinSplit {d N k : ℕ} [NeZero N] (x : Fin k → (Fin d → ZMod N)) : BinSplitConfig d N k :=
  ⟨fun v ↦ (Finset.univ.filter fun j : Fin k ↦ x j = v).card, by
    have hpart : (Finset.univ : Finset (Fin k)) =
        Finset.univ.biUnion fun v : Fin d → ZMod N ↦ Finset.univ.filter fun j ↦ x j = v := by
      ext j; simp
    have hdisj : ((Finset.univ : Finset (Fin d → ZMod N)) :
        Set (Fin d → ZMod N)).PairwiseDisjoint
        (fun v ↦ Finset.univ.filter fun j : Fin k ↦ x j = v) := fun v₁ _ v₂ _ hne ↦
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    have hcard := (congrArg Finset.card hpart).trans (Finset.card_biUnion hdisj)
    simpa using hcard.symm⟩

/-- Coordinate evaluation of `projBinSplit`. -/
@[simp] theorem projBinSplit_val {d N k : ℕ} [NeZero N] (x : Fin k → (Fin d → ZMod N))
    (v : Fin d → ZMod N) :
    (projBinSplit x).1 v = (Finset.univ.filter fun j : Fin k ↦ x j = v).card := by
  rfl

/-- Nonemptiness of `BinSplitConfig d N k` for all `d`, `N ≥ 1`, and `k`. -/
scoped instance instNonemptyBinSplitConfig (d N k : ℕ) [NeZero N] :
    Nonempty (BinSplitConfig d N k) :=
  ⟨projBinSplit (fun _ : Fin k ↦ (0 : Fin d → ZMod N))⟩

private lemma projBinSplit_cons {d N k : ℕ} [NeZero N] (v₀ : Fin d → ZMod N)
    (x : Fin k → (Fin d → ZMod N)) (v : Fin d → ZMod N) :
    (projBinSplit (Fin.cons v₀ x)).1 v =
      (if v₀ = v then 1 else 0) + (projBinSplit x).1 v := by
  simp only [projBinSplit_val, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Every particle configuration `ζ : BinSplitConfig d N k` arises as `projBinSplit x` for some
labeled tuple `x : Fin k → (Fin d → ZMod N)`. -/
theorem projBinSplit_surjective (d N k : ℕ) [NeZero N] :
    Function.Surjective (projBinSplit (d := d) (N := N) (k := k)) := by
  induction k with
  | zero =>
    intro ζ
    refine ⟨Fin.elim0, Subtype.ext (funext fun v ↦ ?_)⟩
    have hv0 : ζ.1 v = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)).trans_eq ζ.2)
    simp [hv0]
  | succ k ih =>
    intro ζ
    have hex : ∃ v₀ : Fin d → ZMod N, 0 < ζ.1 v₀ := by
      by_contra! hall
      have h0 : ∑ v : Fin d → ZMod N, ζ.1 v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (hall v)
      have := ζ.2; omega
    obtain ⟨v₀, hv₀⟩ := hex
    let ζ' : BinSplitConfig d N k := ⟨fun v ↦ if v = v₀ then ζ.1 v₀ - 1 else ζ.1 v, by
      have h1 := (Finset.add_sum_erase Finset.univ (fun v ↦ ζ.1 v) (Finset.mem_univ v₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ
        (fun v ↦ if v = v₀ then ζ.1 v₀ - 1 else ζ.1 v) (Finset.mem_univ v₀)).symm
      have her : ∑ v ∈ Finset.univ.erase v₀, (if v = v₀ then ζ.1 v₀ - 1 else ζ.1 v) =
          ∑ v ∈ Finset.univ.erase v₀, ζ.1 v :=
        Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.ne_of_mem_erase hv)
      rw [h2, ite_eq_left rfl, her]
      have hsum := ζ.2
      omega⟩
    obtain ⟨x', hx'⟩ := ih ζ'
    refine ⟨Fin.cons v₀ x', Subtype.ext (funext fun v ↦ ?_)⟩
    rw [projBinSplit_cons, hx']
    dsimp only [ζ']
    by_cases hv : v = v₀
    · subst hv; simp; omega
    · have hne : v₀ ≠ v := Ne.symm hv
      simp [hv, hne]

private lemma card_filter_projBinSplit_mul_prod_factorial (d N k : ℕ) [NeZero N]
    (ζ : BinSplitConfig d N k) :
    (Finset.univ.filter fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ).card *
      ∏ v : Fin d → ZMod N, (ζ.1 v).factorial = k.factorial := by
  induction k with
  | zero =>
    have hv0 : ∀ v : Fin d → ZMod N, ζ.1 v = 0 := fun v ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)).trans_eq ζ.2)
    have hflt : (Finset.univ.filter fun x : Fin 0 → (Fin d → ZMod N) ↦ projBinSplit x = ζ) =
        {Fin.elim0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0,
        fun _ ↦ Subtype.ext (funext fun v ↦ by simp [hv0 v])⟩
    rw [hflt, Finset.card_singleton, one_mul, Nat.factorial_zero]
    exact Finset.prod_eq_one fun v _ ↦ by rw [hv0 v, Nat.factorial_zero]
  | succ k ih =>
    let F := Finset.univ.filter fun x : Fin (k + 1) → (Fin d → ZMod N) ↦ projBinSplit x = ζ
    let P : ℕ := ∏ v : Fin d → ZMod N, (ζ.1 v).factorial
    have hpart : F.card = ∑ v₀ : Fin d → ZMod N, (F.filter fun x ↦ x 0 = v₀).card := by
      have hbi : F = Finset.univ.biUnion fun v₀ : Fin d → ZMod N ↦ F.filter fun x ↦ x 0 = v₀ := by
        ext x; simp
      have hdisj : ((Finset.univ : Finset (Fin d → ZMod N)) :
          Set (Fin d → ZMod N)).PairwiseDisjoint
          (fun v₀ ↦ F.filter fun x ↦ x 0 = v₀) := fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    have hterm : ∀ v₀ : Fin d → ZMod N,
        (F.filter fun x ↦ x 0 = v₀).card * P = ζ.1 v₀ * k.factorial := fun v₀ ↦ by
      cases hzv : ζ.1 v₀ with
      | zero =>
        have hemp : F.filter (fun x ↦ x 0 = v₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxF := (Finset.mem_filter.mp hx).1
          have hx0 := (Finset.mem_filter.mp hx).2
          have hproj : (projBinSplit x).1 v₀ = ζ.1 v₀ :=
            congrFun (congrArg Subtype.val (Finset.mem_filter.mp hxF).2) v₀
          have hpos : 0 < (projBinSplit x).1 v₀ := by
            rw [projBinSplit_val]
            exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx0⟩⟩
          omega
        rw [hemp, Finset.card_empty, zero_mul, zero_mul]
      | succ m =>
        let ζ' : BinSplitConfig d N k := ⟨fun v ↦ if v = v₀ then m else ζ.1 v, by
          have h1 := (Finset.add_sum_erase Finset.univ (fun v ↦ ζ.1 v) (Finset.mem_univ v₀)).symm
          have h2 := (Finset.add_sum_erase Finset.univ
            (fun v ↦ if v = v₀ then m else ζ.1 v) (Finset.mem_univ v₀)).symm
          have her : ∑ v ∈ Finset.univ.erase v₀, (if v = v₀ then m else ζ.1 v) =
              ∑ v ∈ Finset.univ.erase v₀, ζ.1 v :=
            Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.ne_of_mem_erase hv)
          rw [h2, ite_eq_left rfl, her]
          have hsum := ζ.2; omega⟩
        have hcard_bij : (F.filter fun x ↦ x 0 = v₀).card =
            (Finset.univ.filter fun x' : Fin k → (Fin d → ZMod N) ↦ projBinSplit x' = ζ').card := by
          refine Finset.card_bij (fun x _ ↦ Fin.tail x)
            (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ htail ↦ ?_) (fun x' hx' ↦ ?_)
          · obtain ⟨hxF, hx0⟩ := Finset.mem_filter.mp hx
            have hx_eq : Fin.cons v₀ (Fin.tail x) = x := by
              rw [← hx0]; exact Fin.cons_self_tail x
            have hproj : projBinSplit x = ζ := (Finset.mem_filter.mp hxF).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Subtype.ext (funext fun v ↦ ?_)⟩
            have hc := projBinSplit_cons v₀ (Fin.tail x) v
            rw [hx_eq, hproj] at hc
            dsimp only [ζ']
            by_cases hv : v = v₀
            · subst hv; simp [hzv] at hc ⊢; omega
            · have hne : v₀ ≠ v := Ne.symm hv; simp [hv, hne] at hc ⊢; omega
          · have hx₁0 := (Finset.mem_filter.mp hx₁).2
            have hx₂0 := (Finset.mem_filter.mp hx₂).2
            rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁0, hx₂0, htail]
          · have hproj' : projBinSplit x' = ζ' := (Finset.mem_filter.mp hx').2
            refine ⟨Fin.cons v₀ x', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Subtype.ext (funext fun v ↦ ?_)⟩, rfl⟩, by simp⟩
            rw [projBinSplit_cons, hproj']
            dsimp only [ζ']
            by_cases hv : v = v₀
            · subst hv; simp [hzv]; omega
            · have hne : v₀ ≠ v := Ne.symm hv; simp [hv, hne]
        have hP_eq : P = (m + 1) * ∏ v : Fin d → ZMod N, (ζ'.1 v).factorial := by
          dsimp only [P]
          rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ (ζ.1 v).factorial)
              (Finset.mem_univ v₀),
            ← Finset.mul_prod_erase Finset.univ (fun v ↦ (ζ'.1 v).factorial)
              (Finset.mem_univ v₀)]
          have her : ∏ v ∈ Finset.univ.erase v₀, (ζ.1 v).factorial =
              ∏ v ∈ Finset.univ.erase v₀, (ζ'.1 v).factorial :=
            Finset.prod_congr rfl fun v hv ↦ by
              dsimp only [ζ']; rw [ite_eq_right (Finset.ne_of_mem_erase hv)]
          have hv0' : ζ'.1 v₀ = m := by dsimp only [ζ']; simp
          rw [hzv, Nat.factorial_succ, hv0', her, mul_assoc]
        rw [hcard_bij, hP_eq, ← mul_assoc, mul_comm _ (m + 1), mul_assoc, ih ζ']
    change F.card * P = (k + 1).factorial
    rw [hpart, Finset.sum_mul, Finset.sum_congr rfl fun v₀ _ ↦ hterm v₀, ← Finset.sum_mul,
      ζ.2, Nat.factorial_succ]

/-- Multinomial distribution $\mu_{k, \eta}(\zeta) = \frac{k!}{\prod_x \zeta(x)!} \prod_x
\eta(x)^{\zeta(x)}$ on `BinSplitConfig d N k`. -/
def multinomialDist (d N k : ℕ) [NeZero N] (η : (Fin d → ZMod N) → ℝ)
    (ζ : BinSplitConfig d N k) : ℝ :=
  ((Nat.factorial k : ℝ) / ∏ v : Fin d → ZMod N, (Nat.factorial (ζ.1 v) : ℝ)) *
    ∏ v : Fin d → ZMod N, η v ^ ζ.1 v

/-- Definitional expansion of `multinomialDist`. -/
theorem multinomialDist_def (d N k : ℕ) [NeZero N] (η : (Fin d → ZMod N) → ℝ)
    (ζ : BinSplitConfig d N k) :
    multinomialDist d N k η ζ =
      ((Nat.factorial k : ℝ) / ∏ v : Fin d → ZMod N, (Nat.factorial (ζ.1 v) : ℝ)) *
        ∏ v : Fin d → ZMod N, η v ^ ζ.1 v := by
  rfl

private lemma prod_apply_eq_prod_pow_of_projBinSplit {d N k : ℕ} [NeZero N]
    (η : (Fin d → ZMod N) → ℝ) (x : Fin k → (Fin d → ZMod N)) :
    ∏ j : Fin k, η (x j) = ∏ v : Fin d → ZMod N, η v ^ (projBinSplit x).1 v := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      Finset.univ.biUnion fun v : Fin d → ZMod N ↦ Finset.univ.filter fun j ↦ x j = v := by
    ext j; simp
  have hdisj : ((Finset.univ : Finset (Fin d → ZMod N)) :
      Set (Fin d → ZMod N)).PairwiseDisjoint
      (fun v ↦ Finset.univ.filter fun j : Fin k ↦ x j = v) := fun v₁ _ v₂ _ hne ↦
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
    Finset.prod_const, projBinSplit_val]

/-- Pushforward identity: summing $\prod_{j < k} \eta(x_j)$ over labeled tuples with empirical
configuration `ζ` equals `multinomialDist d N k η ζ`. -/
theorem sum_prod_filter_projBinSplit (d N k : ℕ) [NeZero N] (η : (Fin d → ZMod N) → ℝ)
    (ζ : BinSplitConfig d N k) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ),
        ∏ j : Fin k, η (x j) =
      multinomialDist d N k η ζ := by
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ),
      ∏ j : Fin k, η (x j) = ∏ v : Fin d → ZMod N, η v ^ ζ.1 v := fun x hx ↦ by
    rw [prod_apply_eq_prod_pow_of_projBinSplit, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, multinomialDist_def]
  congr 1
  have hfac_ne : (∏ v : Fin d → ZMod N, ((ζ.1 v).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat := card_filter_projBinSplit_mul_prod_factorial d N k ζ
  have hreal : ((Finset.univ.filter fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ).card :
      ℝ) * ∏ v : Fin d → ZMod N, ((ζ.1 v).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast hnat
  exact eq_div_of_mul_eq hfac_ne hreal

/-- Multinomial theorem: $\sum_{\zeta \in \Omega_{N, k}} \mu_{k, \eta}(\zeta) = (\sum_v \eta(v))^k$.
-/
theorem sum_multinomialDist (d N k : ℕ) [NeZero N] (η : (Fin d → ZMod N) → ℝ) :
    ∑ ζ : BinSplitConfig d N k, multinomialDist d N k η ζ = (∑ v : Fin d → ZMod N, η v) ^ k := by
  simp_rw [← sum_prod_filter_projBinSplit]
  have hpart : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
      Finset.univ.biUnion fun ζ : BinSplitConfig d N k ↦
        Finset.univ.filter fun x ↦ projBinSplit x = ζ := by
    ext x; simp
  have hdisj : ((Finset.univ : Finset (BinSplitConfig d N k)) :
      Set (BinSplitConfig d N k)).PairwiseDisjoint
      (fun ζ ↦ Finset.univ.filter fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ) :=
    fun ζ₁ _ ζ₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.sum_biUnion hdisj, ← hpart, ← Fintype.prod_sum]
  simp [Finset.prod_const]

/-- Whenever `η` is a probability distribution on `Fin d → ZMod N`, `multinomialDist d N k η` is a
probability distribution on `BinSplitConfig d N k`. -/
theorem isProbDist_multinomialDist (d N k : ℕ) [NeZero N] {η : (Fin d → ZMod N) → ℝ}
    (hη : IsProbDist η) : IsProbDist (multinomialDist d N k η) :=
  ⟨fun ζ ↦ by
      rw [multinomialDist_def]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hη.nonneg v) _),
    by rw [sum_multinomialDist, hη.sum_eq_one, one_pow]⟩

/-- Strict positivity of the equilibrium multinomial law $\mu_{k, \pi}$ everywhere on
`BinSplitConfig d N k`. -/
theorem multinomialDist_torusUniform_pos (d N k : ℕ) [NeZero N] (ζ : BinSplitConfig d N k) :
    0 < multinomialDist d N k (torusUniform d N) ζ := by
  rw [multinomialDist_def]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (Finset.prod_pos fun v _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Finset.prod_pos fun v _ ↦ pow_pos (torusUniform_pos v) _)

/-! ### 2. Binomial-Splitting Edge Updates, Rate Matrix, Semigroup, and Reversibility -/

/-- Single-edge binomial-splitting transition matrix on `BinSplitConfig d N k`. -/
def edgeBinSplitMatrix {d N k : ℕ} [NeZero N] (u v : Fin d → ZMod N) :
    Matrix (BinSplitConfig d N k) (BinSplitConfig d N k) ℝ :=
  Matrix.of fun ζ₁ ζ₂ ↦
    if u = v then
      if ζ₁ = ζ₂ then 1 else 0
    else if ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = ζ₁.1 w then
      (Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₂.1 u) : ℝ) / (2 : ℝ) ^ (ζ₁.1 u + ζ₁.1 v)
    else 0

private lemma add_pair_eq_of_eq_outside {d N k : ℕ} [NeZero N] {u v : Fin d → ZMod N}
    (huv : u ≠ v) {ζ₁ ζ₂ : BinSplitConfig d N k}
    (hout : ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = ζ₁.1 w) :
    ζ₂.1 u + ζ₂.1 v = ζ₁.1 u + ζ₁.1 v := by
  let S : Finset (Fin d → ZMod N) := {u, v}
  have h1 := (Finset.sum_add_sum_compl S ζ₁.1).trans ζ₁.2
  have h2 := (Finset.sum_add_sum_compl S ζ₂.1).trans ζ₂.2
  have hcompl : ∑ w ∈ Sᶜ, ζ₂.1 w = ∑ w ∈ Sᶜ, ζ₁.1 w :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact hout w hw.1 hw.2
  rw [Finset.sum_pair huv] at h1 h2
  omega

/-- Symmetry of `edgeBinSplitMatrix u v` in the edge endpoints `(u, v)`. -/
theorem edgeBinSplitMatrix_comm {d N k : ℕ} [NeZero N] (u v : Fin d → ZMod N) :
    edgeBinSplitMatrix (k := k) u v = edgeBinSplitMatrix (k := k) v u := by
  ext ζ₁ ζ₂
  simp only [edgeBinSplitMatrix, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := Ne.symm huv
    rw [ite_eq_right huv, ite_eq_right hvu]
    have hiff : (∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = ζ₁.1 w) ↔
        (∀ w : Fin d → ZMod N, w ≠ v → w ≠ u → ζ₂.1 w = ζ₁.1 w) :=
      ⟨fun h w h1 h2 ↦ h w h2 h1, fun h w h1 h2 ↦ h w h2 h1⟩
    by_cases hout : ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = ζ₁.1 w
    · have hout' := hiff.mp hout
      rw [ite_eq_left hout, ite_eq_left hout']
      have hsum := add_pair_eq_of_eq_outside huv hout
      have hle : ζ₂.1 u ≤ ζ₁.1 u + ζ₁.1 v := by omega
      have hsub : ζ₁.1 u + ζ₁.1 v - ζ₂.1 u = ζ₂.1 v := by omega
      rw [add_comm (ζ₁.1 v) (ζ₁.1 u), ← hsub, Nat.choose_symm hle]
    · have hout' : ¬ ∀ w : Fin d → ZMod N, w ≠ v → w ≠ u → ζ₂.1 w = ζ₁.1 w :=
        mt hiff.mpr hout
      rw [ite_eq_right hout, ite_eq_right hout']

/-- Unordered-edge binomial-splitting matrix indexed by `e : Sym2 (Fin d → ZMod N)`. -/
def sym2BinSplitMatrix {d N k : ℕ} [NeZero N] (e : Sym2 (Fin d → ZMod N)) :
    Matrix (BinSplitConfig d N k) (BinSplitConfig d N k) ℝ :=
  Sym2.lift ⟨edgeBinSplitMatrix, edgeBinSplitMatrix_comm⟩ e

/-- Evaluation of `sym2BinSplitMatrix` on an unordered pair `s(u, v)`. -/
@[simp] theorem sym2BinSplitMatrix_mk {d N k : ℕ} [NeZero N] (u v : Fin d → ZMod N) :
    sym2BinSplitMatrix (k := k) s(u, v) = edgeBinSplitMatrix (k := k) u v := by
  rfl

/-- Exact fiberwise projection identity connecting the $k$-fold product of `edgeAvgMatrix u v` on
labeled $k$-tuples to `edgeBinSplitMatrix u v` on `BinSplitConfig d N k`. -/
theorem sum_prod_edgeAvgMatrix_filter_projBinSplit {d N k : ℕ} [NeZero N]
    (u v : Fin d → ZMod N) (x : Fin k → (Fin d → ZMod N)) (ζ₂ : BinSplitConfig d N k) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin k → (Fin d → ZMod N) ↦ projBinSplit y = ζ₂),
        ∏ j : Fin k, edgeAvgMatrix u v (x j) (y j) =
      edgeBinSplitMatrix u v (projBinSplit x) ζ₂ := by
  by_cases huv : u = v
  · subst huv
    simp_rw [edgeAvgMatrix_self]
    have hprod : ∀ y : Fin k → (Fin d → ZMod N),
        (∏ j : Fin k, (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) (x j) (y j)) =
          if y = x then 1 else 0 := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right hyx]
        obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ y j := by by_contra! h; exact hyx (funext h).symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp_rw [hprod]
    simp only [edgeBinSplitMatrix, Matrix.of_apply, ↓reduceIte]
    by_cases hzx : projBinSplit x = ζ₂
    · rw [ite_eq_left hzx, Finset.sum_eq_single x (fun y _ hy ↦ ite_eq_right hy)
        (fun hx ↦ False.elim (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hzx⟩))),
        ite_eq_left rfl]
    · rw [ite_eq_right hzx]
      exact Finset.sum_eq_zero fun y hy ↦
        ite_eq_right fun (hyx : y = x) ↦ hzx (hyx ▸ (Finset.mem_filter.mp hy).2)
  · let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ x j = u ∨ x j = v
    have hS_card : S.card = (projBinSplit x).1 u + (projBinSplit x).1 v := by
      have hbi : S = (Finset.univ.filter fun j : Fin k ↦ x j = u) ∪
          (Finset.univ.filter fun j : Fin k ↦ x j = v) := by
        ext j; simp [S, Finset.mem_union]
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin k ↦ x j = u)
          (Finset.univ.filter fun j : Fin k ↦ x j = v) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦
          huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbi, Finset.card_union_of_disjoint hdisj, projBinSplit_val, projBinSplit_val]
    let Valid : (Fin k → (Fin d → ZMod N)) → Prop := fun y ↦
      (∀ j ∈ S, y j = u ∨ y j = v) ∧ (∀ j, j ∉ S → y j = x j)
    have hfactor : ∀ (j : Fin k) (y : Fin k → (Fin d → ZMod N)),
        edgeAvgMatrix u v (x j) (y j) =
          if j ∈ S then (if y j = u ∨ y j = v then (1 / 2 : ℝ) else 0)
          else (if y j = x j then 1 else 0) := fun j y ↦ by
      rw [edgeAvgMatrix_apply, edgeAvgUpdate_apply]
      by_cases hjS : j ∈ S
      · have hxj : x j = u ∨ x j = v := (Finset.mem_filter.mp hjS).2
        rw [ite_eq_left hjS]
        have hsum_half : ((Pi.single (x j) (1 : ℝ) : (Fin d → ZMod N) → ℝ) u +
            (Pi.single (x j) (1 : ℝ) : (Fin d → ZMod N) → ℝ) v) / 2 = 1 / 2 := by
          rcases hxj with hxju | hxjv
          · rw [hxju, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm huv)]; ring
          · rw [hxjv, Pi.single_eq_of_ne huv, Pi.single_eq_same]; ring
        by_cases hyj : y j = u ∨ y j = v
        · rw [ite_eq_left hyj, ite_eq_left hyj, hsum_half]
        · rw [ite_eq_right hyj, ite_eq_right hyj, Pi.single_eq_of_ne]
          intro hxy; apply hyj; rw [hxy]; exact hxj
      · have hxj : ¬ (x j = u ∨ x j = v) :=
          fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [ite_eq_right hjS]
        by_cases hyj : y j = u ∨ y j = v
        · have hyx : y j ≠ x j := fun h ↦ hxj (h ▸ hyj)
          rw [ite_eq_left hyj, ite_eq_right hyx]
          rw [not_or] at hxj
          rw [Pi.single_eq_of_ne (Ne.symm hxj.1), Pi.single_eq_of_ne (Ne.symm hxj.2)]; ring
        · rw [ite_eq_right hyj, Pi.single_apply]
    have hprod_val : ∀ y : Fin k → (Fin d → ZMod N),
        (∏ j : Fin k, edgeAvgMatrix u v (x j) (y j)) =
          if Valid y then (1 / 2 : ℝ) ^ S.card else 0 := fun y ↦ by
      classical
      by_cases hV : Valid y
      · rw [ite_eq_left hV, ← Finset.prod_subset (Finset.subset_univ S) (fun j _ hj ↦ by
          rw [hfactor, ite_eq_right hj, ite_eq_left (hV.2 j hj)])]
        have hS_const : ∀ j ∈ S, edgeAvgMatrix u v (x j) (y j) = (1 / 2 : ℝ) := fun j hj ↦ by
          rw [hfactor, ite_eq_left hj, ite_eq_left (hV.1 j hj)]
        rw [Finset.prod_congr rfl hS_const, Finset.prod_const]
      · rw [ite_eq_right hV]
        dsimp only [Valid] at hV
        rw [not_and_or] at hV
        rcases hV with hnot1 | hnot2
        · push Not at hnot1
          obtain ⟨j₀, hj₀S, hne_u, hne_v⟩ := hnot1
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [hfactor, ite_eq_left hj₀S, ite_eq_right (not_or.mpr ⟨hne_u, hne_v⟩)]
        · push Not at hnot2
          obtain ⟨j₀, hj₀S, hne_x⟩ := hnot2
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [hfactor, ite_eq_right hj₀S, ite_eq_right hne_x]
    have hvalid_out : ∀ {y : Fin k → (Fin d → ZMod N)}, Valid y →
        ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → (projBinSplit y).1 w = (projBinSplit x).1 w :=
      fun {y} hy w hwu hwv ↦ by
        simp only [projBinSplit_val]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hjS : j ∈ S
        · have hx_uv := (Finset.mem_filter.mp hjS).2
          have hy_uv := hy.1 j hjS
          constructor
          · intro hyw
            rcases hy_uv with h | h
            · exact False.elim (hwu (hyw.symm.trans h))
            · exact False.elim (hwv (hyw.symm.trans h))
          · intro hxw
            rcases hx_uv with h | h
            · exact False.elim (hwu (hxw.symm.trans h))
            · exact False.elim (hwv (hxw.symm.trans h))
        · rw [hy.2 j hjS]
    have hvalid_u : ∀ {y : Fin k → (Fin d → ZMod N)}, Valid y →
        (projBinSplit y).1 u = (S.filter fun j ↦ y j = u).card := fun {y} hy ↦ by
      rw [projBinSplit_val]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hyu ↦ ⟨by
          by_contra hjS
          have hxj : ¬ (x j = u ∨ x j = v) :=
            fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          exact hxj (Or.inl ((hy.2 j hjS).symm.trans hyu)), hyu⟩,
        fun h ↦ h.2⟩
    classical
    simp only [edgeBinSplitMatrix, Matrix.of_apply, ite_eq_right huv]
    by_cases hout : ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = (projBinSplit x).1 w
    · rw [ite_eq_left hout]
      simp_rw [hprod_val, ← Finset.sum_filter]
      let buildY : Finset (Fin k) → (Fin k → (Fin d → ZMod N)) :=
        fun T j ↦ if j ∈ S then (if j ∈ T then u else v) else x j
      have hcard_eq :
          ((Finset.univ.filter fun y ↦ projBinSplit y = ζ₂).filter Valid).card =
            (S.powersetCard (ζ₂.1 u)).card := by
        refine Finset.card_bij (fun y _ ↦ S.filter fun j ↦ y j = u)
          (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hflt ↦ ?_) (fun T hT ↦ ?_)
        · obtain ⟨hy_proj, hyV⟩ := Finset.mem_filter.mp hy
          have hp : projBinSplit y = ζ₂ := (Finset.mem_filter.mp hy_proj).2
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.filter_subset _ S, ?_⟩
          rw [← hvalid_u hyV, hp]
        · obtain ⟨_, hy₁V⟩ := Finset.mem_filter.mp hy₁
          obtain ⟨_, hy₂V⟩ := Finset.mem_filter.mp hy₂
          ext j
          by_cases hjS : j ∈ S
          · have hmem_iff : j ∈ S.filter (fun i ↦ y₁ i = u) ↔ j ∈ S.filter (fun i ↦ y₂ i = u) :=
              by rw [hflt]
            simp only [Finset.mem_filter, hjS, true_and] at hmem_iff
            by_cases hy₁u : y₁ j = u
            · rw [hy₁u, hmem_iff.mp hy₁u]
            · have hy₂u : y₂ j ≠ u := mt hmem_iff.mpr hy₁u
              rw [(hy₁V.1 j hjS).resolve_left hy₁u, (hy₂V.1 j hjS).resolve_left hy₂u]
          · rw [hy₁V.2 j hjS, hy₂V.2 j hjS]
        · obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
          have hbuildV : Valid (buildY T) :=
            ⟨fun j hjS ↦ by
                dsimp only [buildY]; rw [ite_eq_left hjS]
                by_cases hjT : j ∈ T
                · exact Or.inl (ite_eq_left hjT)
                · exact Or.inr (ite_eq_right hjT),
              fun j hjS ↦ by dsimp only [buildY]; exact ite_eq_right hjS⟩
          have hflt_eq : (S.filter fun j ↦ buildY T j = u) = T := by
            ext j; simp only [Finset.mem_filter, buildY]
            constructor
            · rintro ⟨hjS, hju⟩
              rw [ite_eq_left hjS] at hju
              by_contra hjT
              rw [ite_eq_right hjT] at hju
              exact huv hju.symm
            · intro hjT
              exact ⟨hTS hjT, by rw [ite_eq_left (hTS hjT), ite_eq_left hjT]⟩
          have hproj_u : (projBinSplit (buildY T)).1 u = ζ₂.1 u := by
            rw [hvalid_u hbuildV, hflt_eq, hTcard]
          have hproj_out : ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v →
              (projBinSplit (buildY T)).1 w = ζ₂.1 w := fun w hwu hwv ↦
            (hvalid_out hbuildV w hwu hwv).trans (hout w hwu hwv).symm
          have hproj_v : (projBinSplit (buildY T)).1 v = ζ₂.1 v := by
            have hsum1 := add_pair_eq_of_eq_outside huv (hvalid_out hbuildV)
            have hsum2 := add_pair_eq_of_eq_outside huv hout
            omega
          have hproj_all : projBinSplit (buildY T) = ζ₂ := Subtype.ext (funext fun w ↦ by
            by_cases hwu : w = u
            · subst hwu; exact hproj_u
            · by_cases hwv : w = v
              · subst hwv; exact hproj_v
              · exact hproj_out w hwu hwv)
          exact ⟨buildY T, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj_all⟩, hbuildV⟩, hflt_eq⟩
      rw [Finset.sum_const, hcard_eq, Finset.card_powersetCard, hS_card, nsmul_eq_mul, one_div,
        inv_pow, div_eq_mul_inv]
    · rw [ite_eq_right hout]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [hprod_val]
      refine ite_eq_right fun hyV ↦ hout fun w hwu hwv ↦ ?_
      rw [← (Finset.mem_filter.mp hy).2]
      exact hvalid_out hyV w hwu hwv

/-- Fiberwise projection identity for `sym2EdgeAvgMatrix e` and `sym2BinSplitMatrix e`. -/
theorem sum_prod_sym2EdgeAvgMatrix_filter_projBinSplit {d N k : ℕ} [NeZero N]
    (e : Sym2 (Fin d → ZMod N)) (x : Fin k → (Fin d → ZMod N)) (ζ₂ : BinSplitConfig d N k) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin k → (Fin d → ZMod N) ↦ projBinSplit y = ζ₂),
        ∏ j : Fin k, sym2EdgeAvgMatrix e (x j) (y j) =
      sym2BinSplitMatrix e (projBinSplit x) ζ₂ := by
  induction e using Sym2.ind with
  | _ u v =>
    simp_rw [sym2EdgeAvgMatrix_mk, sym2BinSplitMatrix_mk]
    exact sum_prod_edgeAvgMatrix_filter_projBinSplit u v x ζ₂

/-- `sym2BinSplitMatrix e` is row-stochastic (`IsStochasticMatrix`). -/
theorem isStochasticMatrix_sym2BinSplitMatrix {d N k : ℕ} [NeZero N]
    (e : Sym2 (Fin d → ZMod N)) :
    IsStochasticMatrix (sym2BinSplitMatrix (k := k) e) := by
  refine ⟨fun ζ₁ ζ₂ ↦ ?_, fun ζ₁ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := projBinSplit_surjective d N k ζ₁
    rw [← sum_prod_sym2EdgeAvgMatrix_filter_projBinSplit]
    exact Finset.sum_nonneg fun y _ ↦ Finset.prod_nonneg fun j _ ↦
      (isStochasticMatrix_sym2EdgeAvgMatrix e).nonneg (x j) (y j)
  · obtain ⟨x, rfl⟩ := projBinSplit_surjective d N k ζ₁
    simp_rw [← sum_prod_sym2EdgeAvgMatrix_filter_projBinSplit]
    have hpart : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
        Finset.univ.biUnion fun ζ₂ : BinSplitConfig d N k ↦
          Finset.univ.filter fun y ↦ projBinSplit y = ζ₂ := by
      ext y; simp
    have hdisj : ((Finset.univ : Finset (BinSplitConfig d N k)) :
        Set (BinSplitConfig d N k)).PairwiseDisjoint
        (fun ζ₂ ↦ Finset.univ.filter fun y : Fin k → (Fin d → ZMod N) ↦ projBinSplit y = ζ₂) :=
      fun ζ₁' _ ζ₂' _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
        hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    rw [← Finset.sum_biUnion hdisj, ← hpart, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ ↦ (isStochasticMatrix_sym2EdgeAvgMatrix e).row_sum (x j)

/-- Detailed balance of `edgeBinSplitMatrix u v` with respect to `multinomialDist d N k
(torusUniform d N)`. -/
theorem isReversibleMeasure_edgeBinSplitMatrix {d N k : ℕ} [NeZero N] (u v : Fin d → ZMod N) :
    IsReversibleMeasure (edgeBinSplitMatrix (k := k) u v)
      (multinomialDist d N k (torusUniform d N)) := by
  intro ζ₁ ζ₂
  by_cases hζ : ζ₁ = ζ₂
  · subst hζ; rfl
  · by_cases huv : u = v
    · subst huv
      simp [edgeBinSplitMatrix, hζ, Ne.symm hζ]
    · simp only [edgeBinSplitMatrix, Matrix.of_apply, ite_eq_right huv]
      have hiff : (∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = ζ₁.1 w) ↔
          (∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₁.1 w = ζ₂.1 w) :=
        ⟨fun h w h1 h2 ↦ (h w h1 h2).symm, fun h w h1 h2 ↦ (h w h1 h2).symm⟩
      by_cases hout : ∀ w : Fin d → ZMod N, w ≠ u → w ≠ v → ζ₂.1 w = ζ₁.1 w
      · rw [ite_eq_left hout, ite_eq_left (hiff.mp hout)]
        have hsum := add_pair_eq_of_eq_outside huv hout
        rw [ ← hsum]
        by_cases hle₂ : ζ₂.1 u ≤ ζ₁.1 u + ζ₁.1 v
        · by_cases hle₁ : ζ₁.1 u ≤ ζ₁.1 u + ζ₁.1 v
          · have hsub₂ : ζ₁.1 u + ζ₁.1 v - ζ₂.1 u = ζ₂.1 v := by omega
            have hsub₁ : ζ₁.1 u + ζ₁.1 v - ζ₁.1 u = ζ₁.1 v := by omega
            have hch₂ := Nat.choose_mul_factorial_mul_factorial hle₂
            have hch₁ := Nat.choose_mul_factorial_mul_factorial hle₁
            rw [hsub₂] at hch₂
            rw [hsub₁] at hch₁
            have hcross_nat :
                Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₂.1 u) *
                  ((ζ₂.1 u).factorial * (ζ₂.1 v).factorial) =
                Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₁.1 u) *
                  ((ζ₁.1 u).factorial * (ζ₁.1 v).factorial) := by
              nlinarith [hch₁, hch₂]
            let S : Finset (Fin d → ZMod N) := {u, v}
            have hprod_split : ∀ ζ : BinSplitConfig d N k,
                (∏ w : Fin d → ZMod N, ((ζ.1 w).factorial : ℝ)) =
                  ((ζ.1 u).factorial : ℝ) * ((ζ.1 v).factorial : ℝ) *
                    ∏ w ∈ Sᶜ, ((ζ.1 w).factorial : ℝ) := fun ζ ↦ by
              rw [← Finset.prod_mul_prod_compl S, Finset.prod_pair huv]
            have hcompl_eq : ∏ w ∈ Sᶜ, ((ζ₂.1 w).factorial : ℝ) =
                ∏ w ∈ Sᶜ, ((ζ₁.1 w).factorial : ℝ) :=
              Finset.prod_congr rfl fun w hw ↦ by
                simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton,
                  not_or] at hw
                rw [hout w hw.1 hw.2]
            have hunif_pow : ∀ ζ : BinSplitConfig d N k,
                (∏ w : Fin d → ZMod N, torusUniform d N w ^ ζ.1 w) =
                  (((N : ℝ) ^ d)⁻¹) ^ k := fun ζ ↦ by
              have hpow : ∀ s : Finset (Fin d → ZMod N),
                  (∏ w ∈ s, (((N : ℝ) ^ d)⁻¹) ^ ζ.1 w) =
                    (((N : ℝ) ^ d)⁻¹) ^ (∑ w ∈ s, ζ.1 w) := fun s ↦ by
                classical
                exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
                  rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
              simp_rw [torusUniform_apply]
              rw [hpow Finset.univ, ζ.2]
            have hcross_real :
                (Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₂.1 u) : ℝ) *
                  (((ζ₂.1 u).factorial : ℝ) * ((ζ₂.1 v).factorial : ℝ)) =
                (Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₁.1 u) : ℝ) *
                  (((ζ₁.1 u).factorial : ℝ) * ((ζ₁.1 v).factorial : ℝ)) := by
              exact_mod_cast hcross_nat
            have hpow2_ne : ((2 : ℝ) ^ (ζ₁.1 u + ζ₁.1 v)) ≠ 0 := by positivity
            have huv1_ne : (((ζ₁.1 u).factorial : ℝ) * ((ζ₁.1 v).factorial : ℝ)) ≠ 0 :=
              mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            have huv2_ne : (((ζ₂.1 u).factorial : ℝ) * ((ζ₂.1 v).factorial : ℝ)) ≠ 0 :=
              mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            have hcompl_ne : (∏ w ∈ Sᶜ, ((ζ₁.1 w).factorial : ℝ)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun _ _ ↦
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have h1 : (Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₂.1 u) : ℝ) /
                  (((ζ₁.1 u).factorial : ℝ) * ((ζ₁.1 v).factorial : ℝ)) =
                (Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₁.1 u) : ℝ) /
                  (((ζ₂.1 u).factorial : ℝ) * ((ζ₂.1 v).factorial : ℝ)) := by
              field_simp [huv1_ne, huv2_ne]
              linarith [hcross_real]
            rw [hsum, multinomialDist_def, multinomialDist_def, hunif_pow ζ₁, hunif_pow ζ₂,
              hprod_split ζ₁, hprod_split ζ₂, hcompl_eq]
            calc
              ((Nat.factorial k : ℝ) /
                  (((ζ₁.1 u).factorial : ℝ) * ((ζ₁.1 v).factorial : ℝ) *
                    ∏ w ∈ Sᶜ, ((ζ₁.1 w).factorial : ℝ)) * (((N : ℝ) ^ d)⁻¹) ^ k) *
                ((Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₂.1 u) : ℝ) / (2 : ℝ) ^ (ζ₁.1 u + ζ₁.1 v))
                = ((Nat.factorial k : ℝ) * (((N : ℝ) ^ d)⁻¹) ^ k /
                    ((∏ w ∈ Sᶜ, ((ζ₁.1 w).factorial : ℝ)) * (2 : ℝ) ^ (ζ₁.1 u + ζ₁.1 v))) *
                  ((Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₂.1 u) : ℝ) /
                    (((ζ₁.1 u).factorial : ℝ) * ((ζ₁.1 v).factorial : ℝ))) := by
                    field_simp [huv1_ne, hcompl_ne, hpow2_ne]
              _ = ((Nat.factorial k : ℝ) * (((N : ℝ) ^ d)⁻¹) ^ k /
                    ((∏ w ∈ Sᶜ, ((ζ₁.1 w).factorial : ℝ)) * (2 : ℝ) ^ (ζ₁.1 u + ζ₁.1 v))) *
                  ((Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₁.1 u) : ℝ) /
                    (((ζ₂.1 u).factorial : ℝ) * ((ζ₂.1 v).factorial : ℝ))) := by rw [h1]
              _ = ((Nat.factorial k : ℝ) /
                  (((ζ₂.1 u).factorial : ℝ) * ((ζ₂.1 v).factorial : ℝ) *
                    ∏ w ∈ Sᶜ, ((ζ₁.1 w).factorial : ℝ)) * (((N : ℝ) ^ d)⁻¹) ^ k) *
                ((Nat.choose (ζ₁.1 u + ζ₁.1 v) (ζ₁.1 u) : ℝ) / (2 : ℝ) ^ (ζ₁.1 u + ζ₁.1 v)) := by
                    field_simp [huv2_ne, hcompl_ne, hpow2_ne]
          · omega
        · omega
      · rw [ite_eq_right hout, ite_eq_right (mt hiff.mpr hout), mul_zero, mul_zero]

/-- Detailed balance of `sym2BinSplitMatrix e` with respect to $\mu_{k, \pi}$. -/
theorem isReversibleMeasure_sym2BinSplitMatrix {d N k : ℕ} [NeZero N]
    (e : Sym2 (Fin d → ZMod N)) :
    IsReversibleMeasure (sym2BinSplitMatrix (k := k) e)
      (multinomialDist d N k (torusUniform d N)) := by
  induction e using Sym2.ind with
  | _ u v => rw [sym2BinSplitMatrix_mk]; exact isReversibleMeasure_edgeBinSplitMatrix u v

/-- Jump rate kernel of the $k$-particle binomial splitting process on `BinSplitConfig d N k`,
summing `sym2BinSplitMatrix e` over torus edges `e ∈ (discreteTorusGraph d N).edgeFinset`. -/
def binSplitRate (d N k : ℕ) [NeZero N] (ζ₁ ζ₂ : BinSplitConfig d N k) : ℝ :=
  if ζ₁ = ζ₂ then 0
  else ∑ e ∈ (discreteTorusGraph d N).edgeFinset, sym2BinSplitMatrix e ζ₁ ζ₂

/-- Definitional expansion of `binSplitRate`. -/
theorem binSplitRate_def (d N k : ℕ) [NeZero N] (ζ₁ ζ₂ : BinSplitConfig d N k) :
    binSplitRate d N k ζ₁ ζ₂ =
      if ζ₁ = ζ₂ then 0
      else ∑ e ∈ (discreteTorusGraph d N).edgeFinset, sym2BinSplitMatrix e ζ₁ ζ₂ := by rfl

/-- Off-diagonal nonnegativity of `binSplitRate`. -/
theorem hasNonnegOffDiag_binSplitRate (d N k : ℕ) [NeZero N] :
    ∀ ζ₁ ζ₂ : BinSplitConfig d N k, ζ₁ ≠ ζ₂ → 0 ≤ binSplitRate d N k ζ₁ ζ₂ := fun ζ₁ ζ₂ hne ↦ by
  rw [binSplitRate_def, ite_eq_right hne]
  exact Finset.sum_nonneg fun e _ ↦ (isStochasticMatrix_sym2BinSplitMatrix e).nonneg ζ₁ ζ₂

/-- Detailed balance of `binSplitRate` with respect to $\mu_{k, \pi}$. -/
theorem binSplitRate_reversible (d N k : ℕ) [NeZero N] (ζ₁ ζ₂ : BinSplitConfig d N k) :
    multinomialDist d N k (torusUniform d N) ζ₁ * binSplitRate d N k ζ₁ ζ₂ =
      multinomialDist d N k (torusUniform d N) ζ₂ * binSplitRate d N k ζ₂ ζ₁ := by
  by_cases h : ζ₁ = ζ₂
  · subst h; rfl
  · rw [binSplitRate_def, binSplitRate_def, ite_eq_right h, ite_eq_right (Ne.symm h),
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ isReversibleMeasure_sym2BinSplitMatrix e ζ₁ ζ₂

private lemma jumpRateMatrix_binSplitRate_eq_sum (d N k : ℕ) [NeZero N]
    (ζ₁ ζ₂ : BinSplitConfig d N k) :
    jumpRateMatrix (binSplitRate d N k) ζ₁ ζ₂ =
      ∑ e ∈ (discreteTorusGraph d N).edgeFinset,
        (sym2BinSplitMatrix e ζ₁ ζ₂ - if ζ₁ = ζ₂ then 1 else 0) := by
  by_cases h : ζ₁ = ζ₂
  · subst h
    rw [jumpRateMatrix_diag]
    simp_rw [binSplitRate_def]
    have her : ∑ z ∈ Finset.univ.erase ζ₁,
        (if ζ₁ = z then 0 else ∑ e ∈ (discreteTorusGraph d N).edgeFinset,
          sym2BinSplitMatrix e ζ₁ z) =
        ∑ e ∈ (discreteTorusGraph d N).edgeFinset,
          ∑ z ∈ Finset.univ.erase ζ₁, sym2BinSplitMatrix e ζ₁ z := by
      rw [Finset.sum_congr rfl fun z hz ↦ ite_eq_right (Finset.ne_of_mem_erase hz).symm,
        Finset.sum_comm]
    rw [her, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ite_true]
    have hrow := (isStochasticMatrix_sym2BinSplitMatrix (k := k) e).row_sum ζ₁
    have hsplit := Finset.add_sum_erase Finset.univ (fun z ↦ sym2BinSplitMatrix e ζ₁ z)
      (Finset.mem_univ ζ₁)
    linarith
  · rw [jumpRateMatrix_of_ne _ h, binSplitRate_def, ite_eq_right h]
    exact (Finset.sum_congr rfl fun e _ ↦ by rw [ite_eq_right h, sub_zero]).symm

/-- Continuous-time Markov transition semigroup $P_t^k$ of the $k$-particle binomial splitting
process on `BinSplitConfig d N k`. -/
def binSplitTransition (d N k : ℕ) [NeZero N] (t : ℝ) :
    Matrix (BinSplitConfig d N k) (BinSplitConfig d N k) ℝ :=
  heatKernelMatrix (binSplitRate d N k) t

/-- Definitional expansion of `binSplitTransition`. -/
theorem binSplitTransition_def (d N k : ℕ) [NeZero N] (t : ℝ) :
    binSplitTransition d N k t = heatKernelMatrix (binSplitRate d N k) t := by rfl

/-- For `0 ≤ t`, `binSplitTransition d N k t` is row-stochastic (`IsStochasticMatrix`). -/
theorem isStochasticMatrix_binSplitTransition (d N k : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    IsStochasticMatrix (binSplitTransition d N k t) :=
  ⟨heatKernelMatrix_nonneg (hasNonnegOffDiag_binSplitRate d N k) ht,
    sum_heatKernelMatrix_row (binSplitRate d N k) t⟩

/-- Detailed balance (reversibility) of the transition semigroup `binSplitTransition d N k t` with
respect to $\mu_{k, \pi} = \mathrm{Multinomial}(k, \pi)$. -/
theorem isReversibleMeasure_binSplitTransition (d N k : ℕ) [NeZero N] (t : ℝ) :
    IsReversibleMeasure (binSplitTransition d N k t)
      (multinomialDist d N k (torusUniform d N)) := by
  let w := binSplitRate d N k
  let πk := multinomialDist d N k (torusUniform d N)
  intro ζ₁ ζ₂
  have hQ_rev : ∀ a b : BinSplitConfig d N k,
      πk a * jumpRateMatrix w a b = πk b * jumpRateMatrix w b a := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rfl
    · rw [jumpRateMatrix_of_ne w hab, jumpRateMatrix_of_ne w (Ne.symm hab)]
      exact binSplitRate_reversible d N k a b
  let δ : BinSplitConfig d N k → ℝ := fun z ↦ if z = ζ₂ then 1 else 0
  let u : ℝ → BinSplitConfig d N k → ℝ :=
    fun s x ↦ (πk ζ₂ / πk x) * heatKernelMatrix w s ζ₂ x
  have hu_deriv : ∀ (s : ℝ) (x : BinSplitConfig d N k),
      HasDerivAt (fun r ↦ u r x) (jumpGenerator w (u s) x) s := fun s x ↦ by
    have hπx : πk x ≠ 0 := (multinomialDist_torusUniform_pos d N k x).ne'
    have hck : (fun r ↦ heatKernelMatrix w r ζ₂ x) =
        fun r ↦ ∑ z : BinSplitConfig d N k,
          heatKernelMatrix w s ζ₂ z * jumpSemigroup w (r - s) (fun b ↦ if b = x then 1 else 0) z :=
      funext fun r ↦ by
        have h1 : r = s + (r - s) := by ring
        conv_lhs => rw [h1, heatKernelMatrix_add, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun z _ ↦
          congrArg (heatKernelMatrix w s ζ₂ z * ·)
            (heatKernelMatrix_apply_eq_jumpSemigroup w (r - s) z x)
    have hd_col : HasDerivAt (fun r ↦ heatKernelMatrix w r ζ₂ x)
        (∑ z : BinSplitConfig d N k, heatKernelMatrix w s ζ₂ z * jumpRateMatrix w z x) s := by
      rw [hck]
      have hd_term : ∀ z ∈ (Finset.univ : Finset (BinSplitConfig d N k)),
          HasDerivAt
            (fun r ↦ heatKernelMatrix w s ζ₂ z *
              jumpSemigroup w (r - s) (fun b ↦ if b = x then 1 else 0) z)
            (heatKernelMatrix w s ζ₂ z *
              jumpGenerator w (jumpSemigroup w (s - s) (fun b ↦ if b = x then 1 else 0)) z) s :=
        fun z _ ↦ by
          let f : ℝ → ℝ := fun u ↦ jumpSemigroup w u (fun b ↦ if b = x then 1 else 0) z
          let g : ℝ → ℝ := fun r ↦ r - s
          have hf : HasDerivAt f
              (jumpGenerator w (jumpSemigroup w (g s) (fun b ↦ if b = x then 1 else 0)) z) (g s) :=
            hasDerivAt_jumpSemigroup w _ z (g s)
          have hg : HasDerivAt g 1 s := by simpa [g] using (hasDerivAt_id' s).sub_const s
          simpa [f, g, mul_one] using (hf.comp s hg).const_mul (heatKernelMatrix w s ζ₂ z)
      refine (HasDerivAt.fun_sum hd_term).congr_deriv ?_
      simp only [sub_self, jumpSemigroup_zero_apply]
      refine Finset.sum_congr rfl fun z _ ↦ congrArg (heatKernelMatrix w s ζ₂ z * ·) ?_
      have hm := congrFun (jumpRateMatrix_mulVec w (fun b ↦ if b = x then 1 else 0)) z
      simpa [Matrix.mulVec, dotProduct] using hm.symm
    refine (hd_col.const_mul (πk ζ₂ / πk x)).congr_deriv ?_
    have hgen := (congrFun (jumpRateMatrix_mulVec w (u s)) x).symm
    rw [hgen, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hπz : πk z ≠ 0 := (multinomialDist_torusUniform_pos d N k z).ne'
    have hjz : jumpRateMatrix w z x = πk x * jumpRateMatrix w x z / πk z :=
      eq_div_of_mul_eq hπz (by linarith [hQ_rev z x])
    dsimp only [u]
    rw [hjz]
    field_simp [hπx, hπz]
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt w u hu_deriv t) ζ₁
  have hu0 : u 0 = δ := funext fun x ↦ by
    dsimp only [u, δ]
    rw [heatKernelMatrix_zero, Matrix.one_apply]
    by_cases hx : ζ₂ = x
    · subst hx
      have hπ2 : πk ζ₂ ≠ 0 := (multinomialDist_torusUniform_pos d N k ζ₂).ne'
      rw [ite_eq_left rfl, mul_one, div_self hπ2]
    · have hne : x ≠ ζ₂ := Ne.symm hx
      rw [ite_eq_right hx, ite_eq_right hne, mul_zero]
  rw [hu0, ← heatKernelMatrix_apply_eq_jumpSemigroup] at heq
  dsimp only [u] at heq
  have hπ1 : πk ζ₁ ≠ 0 := (multinomialDist_torusUniform_pos d N k ζ₁).ne'
  rw [binSplitTransition_def]
  field_simp [hπ1] at heq
  dsimp only [w, πk] at heq
  linarith

/-- Stationarity $\mu_{k, \pi} P_t^k = \mu_{k, \pi}$ for all `0 ≤ t`. -/
theorem isStationaryMeasure_binSplitTransition (d N k : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    IsStationaryMeasure (binSplitTransition d N k t)
      (multinomialDist d N k (torusUniform d N)) :=
  (isReversibleMeasure_binSplitTransition d N k t).isStationaryMeasure
    (isStochasticMatrix_binSplitTransition d N k ht)

/-! ### 3. Graphical Intertwining (`eq:intertwining-rel`) and $L^2(\pi)$ TV Upper Bound -/

private def fiberProdObs {d N k : ℕ} [NeZero N] (x : Fin k → (Fin d → ZMod N))
    (ζ' : BinSplitConfig d N k) (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin k → (Fin d → ZMod N) ↦ projBinSplit y = ζ'),
    ∏ j : Fin k, M (x j) (y j)

private lemma continuous_fiberProdObs {d N k : ℕ} [NeZero N] (x : Fin k → (Fin d → ZMod N))
    (ζ' : BinSplitConfig d N k) : Continuous (fiberProdObs x ζ') := by
  unfold fiberProdObs; fun_prop

private lemma fiberProdObs_mul_sym2EdgeAvgMatrix {d N k : ℕ} [NeZero N]
    (x : Fin k → (Fin d → ZMod N)) (ζ' : BinSplitConfig d N k)
    (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) (e : Sym2 (Fin d → ZMod N)) :
    fiberProdObs x ζ' (M * sym2EdgeAvgMatrix e) =
      ∑ ζ'' : BinSplitConfig d N k,
        fiberProdObs x ζ'' M * sym2BinSplitMatrix e ζ'' ζ' := by
  have h1 : fiberProdObs x ζ' (M * sym2EdgeAvgMatrix e) =
      ∑ z : Fin k → (Fin d → ZMod N),
        (∏ j : Fin k, M (x j) (z j)) *
          ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
            ∏ j : Fin k, sym2EdgeAvgMatrix e (z j) (y j) := by
    unfold fiberProdObs
    have hexp : ∀ y : Fin k → (Fin d → ZMod N),
        (∏ j : Fin k, (M * sym2EdgeAvgMatrix e) (x j) (y j)) =
          ∑ z : Fin k → (Fin d → ZMod N),
            (∏ j : Fin k, M (x j) (z j)) * ∏ j : Fin k, sym2EdgeAvgMatrix e (z j) (y j) :=
      fun y ↦ by
        simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1]
  simp_rw [sum_prod_sym2EdgeAvgMatrix_filter_projBinSplit]
  have hpart : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
      Finset.univ.biUnion fun ζ'' : BinSplitConfig d N k ↦
        Finset.univ.filter fun z ↦ projBinSplit z = ζ'' := by
    ext z; simp
  have hdisj : ((Finset.univ : Finset (BinSplitConfig d N k)) :
      Set (BinSplitConfig d N k)).PairwiseDisjoint
      (fun ζ'' ↦ Finset.univ.filter fun z : Fin k → (Fin d → ZMod N) ↦ projBinSplit z = ζ'') :=
    fun ζ₁ _ ζ₂ _ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ζ'' _ ↦ ?_
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2],
    ← Finset.sum_mul, fiberProdObs]

private lemma matrixAvgGenerator_fiberProdObs {d N k : ℕ} [NeZero N]
    (x : Fin k → (Fin d → ZMod N)) (ζ' : BinSplitConfig d N k)
    (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) :
    matrixAvgGenerator d N (fiberProdObs x ζ') M =
      ∑ ζ'' : BinSplitConfig d N k,
        fiberProdObs x ζ'' M * jumpRateMatrix (binSplitRate d N k) ζ'' ζ' := by
  rw [matrixAvgGenerator_def]
  have hself : ∀ e : Sym2 (Fin d → ZMod N),
      fiberProdObs x ζ' M =
        ∑ ζ'' : BinSplitConfig d N k,
          fiberProdObs x ζ'' M * (if ζ'' = ζ' then 1 else 0) := fun _ ↦ by
    simp
  have hcongr : ∀ e ∈ (discreteTorusGraph d N).edgeFinset,
      fiberProdObs x ζ' (M * sym2EdgeAvgMatrix e) - fiberProdObs x ζ' M =
        ∑ ζ'' : BinSplitConfig d N k,
          fiberProdObs x ζ'' M * (sym2BinSplitMatrix e ζ'' ζ' - if ζ'' = ζ' then 1 else 0) :=
    fun e _ ↦ by
      rw [fiberProdObs_mul_sym2EdgeAvgMatrix, hself e, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ζ'' _ ↦ by
    rw [← Finset.mul_sum, ← jumpRateMatrix_binSplitRate_eq_sum]

/-- Exact graphical representation of `binSplitTransition d N k t (projBinSplit x) ζ'` as the
expected empirical projection of $k$ particles evolving in the shared Poisson clock environment
`avgEnvLaw d N`. -/
theorem binSplitTransition_projBinSplit_eq_integral (d N k : ℕ) [NeZero N]
    (x : Fin k → (Fin d → ZMod N)) (ζ' : BinSplitConfig d N k) {t : ℝ} (ht : 0 ≤ t) :
    binSplitTransition d N k t (projBinSplit x) ζ' =
      ∫ ω, ∑ y ∈ Finset.univ.filter (fun y : Fin k → (Fin d → ZMod N) ↦ projBinSplit y = ζ'),
        ∏ j : Fin k, etaKernel d N t (x j) (y j) ω ∂avgEnvLaw d N := by
  let w := binSplitRate d N k
  let πk := multinomialDist d N k (torusUniform d N)
  let ζ₀ := projBinSplit x
  let m : ℝ → BinSplitConfig d N k → ℝ :=
    fun s ζ ↦ ∫ ω, fiberProdObs x ζ (etaTransition d N 0 s ω) ∂avgEnvLaw d N
  let v₀ : BinSplitConfig d N k → ℝ := fun ζ ↦ if ζ = ζ₀ then (πk ζ₀)⁻¹ else 0
  let v : ℝ → BinSplitConfig d N k → ℝ :=
    fun s ζ ↦ if 0 ≤ s then m s ζ / πk ζ else jumpSemigroup w s v₀ ζ
  have hm0 : m 0 = fun ζ ↦ if ζ = ζ₀ then 1 else 0 := funext fun ζ ↦ by
    dsimp only [m]
    have h1 : fiberProdObs x ζ 1 = if ζ = ζ₀ then 1 else 0 := by
      unfold fiberProdObs
      have hp : ∀ y : Fin k → (Fin d → ZMod N),
          (∏ j : Fin k, (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) (x j) (y j)) =
            if y = x then 1 else 0 := fun y ↦ by
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [ite_eq_right hyx]
          obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ y j := by by_contra! h; exact hyx (funext h).symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      simp_rw [hp]
      by_cases hζ : ζ = ζ₀
      · subst hζ
        rw [ite_eq_left rfl, Finset.sum_eq_single x (fun y _ hy ↦ ite_eq_right hy)
          (fun hx ↦ False.elim (hx (Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, show projBinSplit x = ζ₀ from rfl⟩))),
          ite_eq_left rfl]
      · rw [ite_eq_right hζ]
        exact Finset.sum_eq_zero fun y hy ↦
          ite_eq_right fun hyx ↦ hζ ((hyx ▸ (Finset.mem_filter.mp hy).2).symm)
    simp [etaTransition_self, h1]
  have hv_zero : v 0 = v₀ := funext fun ζ ↦ by
    dsimp only [v, v₀]
    rw [ite_eq_left le_rfl, hm0]
    by_cases hζ : ζ = ζ₀
    · subst hζ; simp [div_eq_inv_mul]
    · simp [hζ]
  have hQ_rev : ∀ a b : BinSplitConfig d N k,
      πk a * jumpRateMatrix w a b = πk b * jumpRateMatrix w b a := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rfl
    · rw [jumpRateMatrix_of_ne w hab, jumpRateMatrix_of_ne w (Ne.symm hab)]
      exact binSplitRate_reversible d N k a b
  have hm_deriv_Ici : ∀ {s : ℝ}, 0 ≤ s → ∀ ζ : BinSplitConfig d N k,
      HasDerivWithinAt (fun r ↦ m r ζ / πk ζ)
        (jumpGenerator w (fun b ↦ m s b / πk b) ζ) (Set.Ici 0) s := by
    intro s hs ζ
    have hd := (hasDerivWithinAt_integral_etaTransition d N
      (continuous_fiberProdObs x ζ) hs).div_const (πk ζ)
    refine hd.congr_deriv ?_
    simp_rw [matrixAvgGenerator_fiberProdObs]
    have hint_term : ∀ ζ'' ∈ (Finset.univ : Finset (BinSplitConfig d N k)),
        Integrable (fun ω ↦ fiberProdObs x ζ'' (etaTransition d N 0 s ω) *
          jumpRateMatrix w ζ'' ζ) (avgEnvLaw d N) := fun ζ'' _ ↦
      (integrable_comp_etaTransition d N (continuous_fiberProdObs x ζ'') 0 s).mul_const _
    rw [integral_finsetSum Finset.univ hint_term,
      ← congrFun (jumpRateMatrix_mulVec w (fun b ↦ m s b / πk b)) ζ, Matrix.mulVec, dotProduct,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun ζ'' _ ↦ ?_
    rw [integral_mul_const]
    change (m s ζ'' * jumpRateMatrix w ζ'' ζ) / πk ζ = jumpRateMatrix w ζ ζ'' * (m s ζ'' / πk ζ'')
    have hπζ : πk ζ ≠ 0 := (multinomialDist_torusUniform_pos d N k ζ).ne'
    have hπζ'' : πk ζ'' ≠ 0 := (multinomialDist_torusUniform_pos d N k ζ'').ne'
    have hj : jumpRateMatrix w ζ'' ζ = πk ζ * jumpRateMatrix w ζ ζ'' / πk ζ'' :=
      eq_div_of_mul_eq hπζ'' (by linarith [hQ_rev ζ'' ζ])
    rw [hj]
    field_simp [hπζ, hπζ'']
  have hv_deriv : ∀ (s : ℝ) (ζ : BinSplitConfig d N k),
      HasDerivAt (fun r ↦ v r ζ) (jumpGenerator w (v s) ζ) s := fun s ζ ↦ by
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · have heq : (fun r ↦ v r ζ) =ᶠ[𝓝 s] fun r ↦ m r ζ / πk ζ := by
        filter_upwards [Ioi_mem_nhds hs] with r hr; simp [v, hr.le]
      have hvs : v s = fun b ↦ m s b / πk b := funext fun b ↦ by simp [v, hs.le]
      rw [hvs]
      exact ((hm_deriv_Ici hs.le ζ).hasDerivAt (Ici_mem_nhds hs)).congr_of_eventuallyEq heq
    · have hvs0 : (fun b ↦ m 0 b / πk b) = v 0 := by
        rw [hv_zero]; ext b; rw [hm0]; by_cases hb : b = ζ₀ <;> simp [v₀, hb, div_eq_inv_mul]
      have h1 : HasDerivWithinAt (fun r ↦ v r ζ) (jumpGenerator w (v 0) ζ) (Set.Ici 0) 0 := by
        have hd := hm_deriv_Ici le_rfl ζ
        rw [hvs0] at hd
        exact hd.congr (fun r hr ↦ by simp [v, Set.mem_Ici.mp hr]) (congrFun hvs0.symm ζ)
      have h2 : HasDerivWithinAt (fun r ↦ v r ζ) (jumpGenerator w (v 0) ζ) (Set.Iic 0) 0 := by
        have hd : HasDerivWithinAt (fun r ↦ jumpSemigroup w r v₀ ζ)
            (jumpGenerator w (v 0) ζ) (Set.Iic 0) 0 := by
          have h0 : jumpGenerator w (v 0) ζ = jumpGenerator w (jumpSemigroup w 0 v₀) ζ := by
            rw [hv_zero, jumpSemigroup_zero_apply]
          rw [h0]; exact (hasDerivAt_jumpSemigroup w v₀ ζ 0).hasDerivWithinAt
        refine hd.congr (fun r hr ↦ ?_) (by rw [hv_zero, jumpSemigroup_zero_apply])
        rcases eq_or_lt_of_le hr with rfl | hneg
        · rw [hv_zero, jumpSemigroup_zero_apply]
        · simp [v, not_le.mpr hneg]
      have hunion := h1.union h2
      rwa [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    · have heq : (fun r ↦ v r ζ) =ᶠ[𝓝 s] fun r ↦ jumpSemigroup w r v₀ ζ := by
        filter_upwards [Iio_mem_nhds hs] with r hr; simp [v, not_le.mpr hr]
      have hvs : v s = jumpSemigroup w s v₀ := funext fun b ↦ by simp [v, not_le.mpr hs]
      rw [hvs]
      exact (hasDerivAt_jumpSemigroup w v₀ ζ s).congr_of_eventuallyEq heq
  have heq_semi := congrFun (eq_jumpSemigroup_of_hasDerivAt w v hv_deriv t) ζ'
  rw [hv_zero, ← heatKernelMatrix_mulVec] at heq_semi
  have hvt : v t ζ' = m t ζ' / πk ζ' := by simp [v, ht]
  have hrhs : (heatKernelMatrix w t *ᵥ v₀) ζ' = heatKernelMatrix w t ζ' ζ₀ * (πk ζ₀)⁻¹ := by
    simp only [Matrix.mulVec, dotProduct, v₀]
    rw [Finset.sum_eq_single ζ₀ (fun b _ hb ↦ by simp [hb])
      (fun h0 ↦ False.elim (h0 (Finset.mem_univ ζ₀))), ite_eq_left rfl]
  rw [hvt, hrhs] at heq_semi
  have hrev_t := isReversibleMeasure_binSplitTransition d N k t ζ₀ ζ'
  rw [binSplitTransition_def] at hrev_t ⊢
  have hπ0 : πk ζ₀ ≠ 0 := (multinomialDist_torusUniform_pos d N k ζ₀).ne'
  have hπ' : πk ζ' ≠ 0 := (multinomialDist_torusUniform_pos d N k ζ').ne'
  have hm_eq : m t ζ' = heatKernelMatrix w t ζ₀ ζ' := by
    have h1 : m t ζ' * πk ζ₀ = heatKernelMatrix w t ζ' ζ₀ * πk ζ' := by
      have hmul : m t ζ' / πk ζ' * (πk ζ' * πk ζ₀) =
          heatKernelMatrix w t ζ' ζ₀ * (πk ζ₀)⁻¹ * (πk ζ' * πk ζ₀) :=
        congrArg (· * (πk ζ' * πk ζ₀)) heq_semi
      have hl : m t ζ' / πk ζ' * (πk ζ' * πk ζ₀) = m t ζ' * πk ζ₀ := by
        rw [← mul_assoc, div_mul_cancel₀ _ hπ']
      have hr : heatKernelMatrix w t ζ' ζ₀ * (πk ζ₀)⁻¹ * (πk ζ' * πk ζ₀) =
          heatKernelMatrix w t ζ' ζ₀ * πk ζ' := by
        rw [mul_comm (πk ζ') (πk ζ₀), ← mul_assoc, inv_mul_cancel_right₀ hπ0]
      rwa [hl, hr] at hmul
    exact mul_right_cancel₀ hπ0 (by dsimp only [w, πk] at h1 ⊢; linarith [h1, hrev_t])
  rw [← hm_eq]
  dsimp only [m, fiberProdObs]
  simp_rw [etaKernel_def]

/-- Multinomial intertwining relation: for every `ξ : (Fin d → ZMod N) → ℝ`, `0 ≤ t`, and
`ζ' : BinSplitConfig d N k`,
$(\mu_{k, \xi} P_t^k)(\zeta') = \mathbb{E}[\mu_{k, \eta_t^\xi}(\zeta')]$. -/
theorem vecMul_multinomialDist_binSplitTransition (d N k : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) (ζ' : BinSplitConfig d N k) :
    (multinomialDist d N k ξ ᵥ* binSplitTransition d N k t) ζ' =
      ∫ ω, multinomialDist d N k (etaProcess d N ξ t ω) ζ' ∂avgEnvLaw d N := by
  have hlhs : (multinomialDist d N k ξ ᵥ* binSplitTransition d N k t) ζ' =
      ∑ x : Fin k → (Fin d → ZMod N), (∏ j : Fin k, ξ (x j)) *
        binSplitTransition d N k t (projBinSplit x) ζ' := by
    simp only [Matrix.vecMul, dotProduct, ← sum_prod_filter_projBinSplit]
    simp_rw [Finset.sum_mul]
    have hpart : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
        Finset.univ.biUnion fun ζ : BinSplitConfig d N k ↦
          Finset.univ.filter fun x ↦ projBinSplit x = ζ := by
      ext x; simp
    have hdisj : ((Finset.univ : Finset (BinSplitConfig d N k)) :
        Set (BinSplitConfig d N k)).PairwiseDisjoint
        (fun ζ ↦ Finset.univ.filter fun x : Fin k → (Fin d → ZMod N) ↦ projBinSplit x = ζ) :=
      fun ζ₁ _ ζ₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]
  rw [hlhs]
  simp_rw [binSplitTransition_projBinSplit_eq_integral d N k _ ζ' ht, ← integral_const_mul]
  have hint : ∀ x ∈ (Finset.univ : Finset (Fin k → (Fin d → ZMod N))),
      Integrable (fun ω ↦ (∏ j : Fin k, ξ (x j)) *
        ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
          ∏ j : Fin k, etaKernel d N t (x j) (y j) ω) (avgEnvLaw d N) := fun x _ ↦ by
    simp_rw [etaKernel_def]
    exact (integrable_comp_etaTransition d N (continuous_fiberProdObs x ζ') 0 t).const_mul _
  rw [← integral_finsetSum Finset.univ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← sum_prod_filter_projBinSplit]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j u ↦ ξ u * etaKernel d N t u (y j) ω)]
  exact Finset.prod_congr rfl fun j _ ↦ (etaProcess_eq_sum_etaKernel d N ξ t ω (y j)).symm

/-- Worst-case total-variation distance to equilibrium
$d_{N, k}(t) = \sup_{\mu \in \mathcal{P}(\Omega_k)} \|\mu P_t^k - \mu_{k, \pi}\|_{\mathrm{TV}}$. -/
def binSplitTvDist (d N k : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : BinSplitConfig d N k → ℝ, IsProbDist μ ∧
    r = tvDistVec (μ ᵥ* binSplitTransition d N k t) (multinomialDist d N k (torusUniform d N))}

/-- Definitional expansion of `binSplitTvDist`. -/
theorem binSplitTvDist_def (d N k : ℕ) [NeZero N] (t : ℝ) :
    binSplitTvDist d N k t =
      sSup {r : ℝ | ∃ μ : BinSplitConfig d N k → ℝ, IsProbDist μ ∧
        r = tvDistVec (μ ᵥ* binSplitTransition d N k t)
          (multinomialDist d N k (torusUniform d N))} := by rfl

/-- Nonnegativity `0 ≤ binSplitTvDist d N k t`. -/
theorem binSplitTvDist_nonneg (d N k : ℕ) [NeZero N] (t : ℝ) : 0 ≤ binSplitTvDist d N k t :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvDistVec_nonneg _ _

private lemma bddAbove_binSplitTvDist_set (d N k : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    BddAbove {r : ℝ | ∃ μ : BinSplitConfig d N k → ℝ, IsProbDist μ ∧
      r = tvDistVec (μ ᵥ* binSplitTransition d N k t) (multinomialDist d N k (torusUniform d N))} :=
  ⟨1, fun _ ⟨_, hμ, hr⟩ ↦ hr ▸ tvDistVec_le_one
    ((isStochasticMatrix_binSplitTransition d N k ht).vecMul_isProbDist hμ)
    (isProbDist_multinomialDist d N k (isProbDist_torusUniform d N))⟩

/-- For `0 ≤ t`, `binSplitTvDist d N k t ≤ 1`. -/
theorem binSplitTvDist_le_one (d N k : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    binSplitTvDist d N k t ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, hμ, hr⟩ ↦ hr ▸ tvDistVec_le_one
    ((isStochasticMatrix_binSplitTransition d N k ht).vecMul_isProbDist hμ)
    (isProbDist_multinomialDist d N k (isProbDist_torusUniform d N))) zero_le_one

/-- Every initial distribution `μ` on `BinSplitConfig d N k` has TV distance at most
`binSplitTvDist d N k t` for `0 ≤ t`. -/
theorem tvDistVec_le_binSplitTvDist (d N k : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    {μ : BinSplitConfig d N k → ℝ} (hμ : IsProbDist μ) :
    tvDistVec (μ ᵥ* binSplitTransition d N k t) (multinomialDist d N k (torusUniform d N)) ≤
      binSplitTvDist d N k t :=
  le_csSup (bddAbove_binSplitTvDist_set d N k ht) ⟨μ, hμ, rfl⟩

private lemma sq_integral_le_integral_sq' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hrew : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 :=
    funext fun _ ↦ by ring
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂μ = (∫ ω, (f ω) ^ 2 ∂μ) - m ^ 2 := by
    rw [hrew, integral_add (f := fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) (g := fun _ ↦ m ^ 2)
        (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun ω ↦ (f ω) ^ 2) (g := fun ω ↦ 2 * m * f ω) hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    dsimp only [m]; ring
  linarith

private lemma exp_sub_one_le_exp_one_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 ≤ Real.exp 1 * s := by
  have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have h2 : (1 - s) * Real.exp s ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have h3 : s * Real.exp s ≤ Real.exp 1 * s := by
    rw [mul_comm (Real.exp 1) s]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs1) hs0
  linarith

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (hfa.trans hfga)

private lemma tvDistVec_prod_le_sqrt_exp_sum_chiSq {d N k : ℕ} [NeZero N]
    (p : Fin k → (Fin d → ZMod N) → ℝ) (hp : ∀ j : Fin k, IsProbDist (p j)) :
    tvDistVec (fun y : Fin k → (Fin d → ZMod N) ↦ ∏ j : Fin k, p j (y j))
        (fun y : Fin k → (Fin d → ZMod N) ↦ ∏ j : Fin k, torusUniform d N (y j)) ≤
      Real.sqrt (Real.exp 1 * ∑ j : Fin k, ∑ v : Fin d → ZMod N,
        torusUniform d N v * (p j v / torusUniform d N v - 1) ^ 2) := by
  let P : (Fin k → (Fin d → ZMod N)) → ℝ := fun y ↦ ∏ j : Fin k, p j (y j)
  let Q : (Fin k → (Fin d → ZMod N)) → ℝ := fun y ↦ ∏ j : Fin k, torusUniform d N (y j)
  have hP_prob : IsProbDist P :=
    ⟨fun y ↦ Finset.prod_nonneg fun j _ ↦ (hp j).nonneg (y j),
      by dsimp only [P]; rw [← Fintype.prod_sum]
         exact Finset.prod_eq_one fun j _ ↦ (hp j).sum_eq_one⟩
  have hQ_prob : IsProbDist Q :=
    ⟨fun y ↦ Finset.prod_nonneg fun j _ ↦ (torusUniform_pos (y j)).le,
      by dsimp only [Q]; rw [← Fintype.prod_sum]
         exact Finset.prod_eq_one fun _ _ ↦ (isProbDist_torusUniform d N).sum_eq_one⟩
  have hQ_pos : ∀ y : Fin k → (Fin d → ZMod N), 0 < Q y :=
    fun y ↦ Finset.prod_pos fun j _ ↦ torusUniform_pos (y j)
  let χ : Fin k → ℝ := fun j ↦ ∑ v : Fin d → ZMod N,
    torusUniform d N v * (p j v / torusUniform d N v - 1) ^ 2
  have hχ_nn : ∀ j, 0 ≤ χ j := fun j ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (torusUniform_pos v).le (sq_nonneg _)
  let S : ℝ := ∑ j : Fin k, χ j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hχ_nn j
  by_cases hS1 : S ≤ 1
  · have hcs : (2 * tvDistVec P Q) ^ 2 ≤ ∑ y : Fin k → (Fin d → ZMod N),
        Q y * (P y / Q y - 1) ^ 2 := by
      have h2tv : 2 * tvDistVec P Q = ∑ y : Fin k → (Fin d → ZMod N), Q y * |P y / Q y - 1| := by
        rw [tvDistVec_apply, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hQy := hQ_pos y
        have hrew : P y - Q y = Q y * (P y / Q y - 1) := by field_simp [hQy.ne']
        rw [hrew, abs_mul, abs_of_pos hQy]
      rw [h2tv]
      have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
        Even.convexOn_pow (by decide : Even 2)
      simpa [smul_eq_mul, sq_abs] using hconv.map_sum_le (t := Finset.univ)
        (p := fun y ↦ |P y / Q y - 1|) (fun y _ ↦ (hQ_pos y).le) hQ_prob.sum_eq_one
        (fun _ _ ↦ Set.mem_univ _)
    have hprod_chi : (∑ y : Fin k → (Fin d → ZMod N), Q y * (P y / Q y - 1) ^ 2) =
        (∏ j : Fin k, (1 + χ j)) - 1 := by
      have hexp_y : (∑ y : Fin k → (Fin d → ZMod N), Q y * (P y / Q y - 1) ^ 2) =
          (∑ y : Fin k → (Fin d → ZMod N), P y ^ 2 / Q y) - 1 := by
        have hcongr : ∀ y : Fin k → (Fin d → ZMod N),
            Q y * (P y / Q y - 1) ^ 2 = P y ^ 2 / Q y - 2 * P y + Q y := fun y ↦ by
          have hQy := (hQ_pos y).ne'; field_simp [hQy]; ring
        simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hP_prob.sum_eq_one, hQ_prob.sum_eq_one]; ring
      have hfac_coord : ∀ j : Fin k,
          (∑ v : Fin d → ZMod N, p j v ^ 2 / torusUniform d N v) = 1 + χ j := fun j ↦ by
        dsimp only [χ]
        have hc : ∀ v : Fin d → ZMod N,
            torusUniform d N v * (p j v / torusUniform d N v - 1) ^ 2 =
              p j v ^ 2 / torusUniform d N v - 2 * p j v + torusUniform d N v := fun v ↦ by
          have hπv := (torusUniform_pos v).ne'; field_simp [hπv]; ring
        simp_rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          (hp j).sum_eq_one, (isProbDist_torusUniform d N).sum_eq_one]; ring
      rw [hexp_y]
      have hprod_sum : (∑ y : Fin k → (Fin d → ZMod N), P y ^ 2 / Q y) =
          ∏ j : Fin k, ∑ v : Fin d → ZMod N, p j v ^ 2 / torusUniform d N v := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [P, Q]
        rw [← Finset.prod_pow, Finset.prod_div_distrib]
      rw [hprod_sum, Finset.prod_congr rfl fun j _ ↦ hfac_coord j]
    have hprod_le_exp : (∏ j : Fin k, (1 + χ j)) ≤ Real.exp S := by
      calc
        (∏ j : Fin k, (1 + χ j))
          ≤ ∏ j : Fin k, Real.exp (χ j) :=
            prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ by linarith [hχ_nn j])
              (fun j _ ↦ by linarith [Real.add_one_le_exp (χ j)])
        _ = Real.exp S := (Real.exp_sum Finset.univ χ).symm
    have hsq_le : (tvDistVec P Q) ^ 2 ≤ Real.exp 1 * S := by
      have h4 : 4 * (tvDistVec P Q) ^ 2 ≤ Real.exp 1 * S := calc
        4 * (tvDistVec P Q) ^ 2 = (2 * tvDistVec P Q) ^ 2 := by ring
        _ ≤ (∏ j : Fin k, (1 + χ j)) - 1 := by rwa [← hprod_chi]
        _ ≤ Real.exp S - 1 := by linarith [hprod_le_exp]
        _ ≤ Real.exp 1 * S := exp_sub_one_le_exp_one_mul hS_nn hS1
      nlinarith [sq_nonneg (tvDistVec P Q)]
    exact Real.le_sqrt_of_sq_le hsq_le
  · replace hS1 : 1 < S := not_le.mp hS1
    have h1_le : 1 ≤ Real.exp 1 * S := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    have hsqrt_le : (1 : ℝ) ≤ Real.sqrt (Real.exp 1 * S) := by
      simpa using Real.sqrt_le_sqrt h1_le
    exact (tvDistVec_le_one hP_prob hQ_prob).trans hsqrt_le

/-- Upper bound on the $k$-particle binomial splitting total-variation distance in terms of the
single-particle $L^2(\pi)$ moment: for all `d N k : ℕ` with `[NeZero N]` and `0 ≤ t`,
$d_{N, k}(t) \le \sqrt{e k}\,\mathbb{E}[\|\eta_t(0, \cdot) / \pi - 1\|_2^2]^{1/2}$. -/
theorem binSplitTvDist_le_sqrt_exp_mul_avgLpMoment (d N k : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    binSplitTvDist d N k t ≤
      Real.sqrt (Real.exp 1 * (k : ℝ)) * Real.sqrt (avgLpMoment d N 2 (Pi.single 0 1) t) := by
  let πu := torusUniform d N
  let πk := multinomialDist d N k πu
  let Bnd : ℝ := Real.sqrt (Real.exp 1 * (k : ℝ)) * Real.sqrt (avgLpMoment d N 2 (Pi.single 0 1) t)
  have hBnd_nn : 0 ≤ Bnd := by positivity
  have hrow_le : ∀ ζ₀ : BinSplitConfig d N k,
      tvDistVec (binSplitTransition d N k t ζ₀) πk ≤ Bnd := fun ζ₀ ↦ by
    obtain ⟨x₀, rfl⟩ := projBinSplit_surjective d N k ζ₀
    let Pω : AvgEnv d N → (Fin k → (Fin d → ZMod N)) → ℝ :=
      fun ω y ↦ ∏ j : Fin k, etaKernel d N t (x₀ j) (y j) ω
    let Q : (Fin k → (Fin d → ZMod N)) → ℝ := fun y ↦ ∏ j : Fin k, πu (y j)
    have htv_proj : tvDistVec (binSplitTransition d N k t (projBinSplit x₀)) πk ≤
        ∫ ω, tvDistVec (Pω ω) Q ∂avgEnvLaw d N := by
      have hdiff_ζ' : ∀ ζ' : BinSplitConfig d N k,
          |binSplitTransition d N k t (projBinSplit x₀) ζ' - πk ζ'| ≤
            ∫ ω, ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
              |Pω ω y - Q y| ∂avgEnvLaw d N := fun ζ' ↦ by
        have hπk_eq : πk ζ' = ∫ _ω, ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
            Q y ∂avgEnvLaw d N := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
          exact (sum_prod_filter_projBinSplit d N k πu ζ').symm
        have hint_P : Integrable
            (fun ω ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'), Pω ω y)
            (avgEnvLaw d N) := by
          dsimp only [Pω]; simp_rw [etaKernel_def]
          exact integrable_comp_etaTransition d N (continuous_fiberProdObs x₀ ζ') 0 t
        have hint_abs : Integrable
            (fun ω ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'), |Pω ω y - Q y|)
            (avgEnvLaw d N) :=
          integrable_finsetSum _ fun y _ ↦ by
            dsimp only [Pω]; simp_rw [etaKernel_def]
            exact integrable_comp_etaTransition d N
              (F := fun M ↦ |(∏ j : Fin k, M (x₀ j) (y j)) - Q y|) (by fun_prop) 0 t
        rw [binSplitTransition_projBinSplit_eq_integral d N k x₀ ζ' ht, hπk_eq,
          ← integral_sub hint_P (integrable_const _)]
        refine abs_integral_le_integral_abs.trans
          (integral_mono (hint_P.sub (integrable_const _)).abs hint_abs fun ω ↦ ?_)
        dsimp only
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      have hint_ζ' : ∀ ζ' ∈ (Finset.univ : Finset (BinSplitConfig d N k)),
          Integrable (fun ω ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
            |Pω ω y - Q y|) (avgEnvLaw d N) := fun ζ' _ ↦
        integrable_finsetSum _ fun y _ ↦ by
          dsimp only [Pω]; simp_rw [etaKernel_def]
          exact integrable_comp_etaTransition d N
            (F := fun M ↦ |(∏ j : Fin k, M (x₀ j) (y j)) - Q y|) (by fun_prop) 0 t
      have hpart : (Finset.univ : Finset (Fin k → (Fin d → ZMod N))) =
          Finset.univ.biUnion fun ζ' : BinSplitConfig d N k ↦
            Finset.univ.filter fun y ↦ projBinSplit y = ζ' := by
        ext y; simp
      have hdisj : ((Finset.univ : Finset (BinSplitConfig d N k)) :
          Set (BinSplitConfig d N k)).PairwiseDisjoint
          (fun ζ' ↦ Finset.univ.filter fun y : Fin k → (Fin d → ZMod N) ↦ projBinSplit y = ζ') :=
        fun ζ₁ _ ζ₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
          hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
      rw [tvDistVec_apply]
      calc
        (1 / 2 : ℝ) * ∑ ζ' : BinSplitConfig d N k,
            |binSplitTransition d N k t (projBinSplit x₀) ζ' - πk ζ'|
          ≤ (1 / 2 : ℝ) * ∑ ζ' : BinSplitConfig d N k,
              ∫ ω, ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
                |Pω ω y - Q y| ∂avgEnvLaw d N :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ζ' _ ↦ hdiff_ζ' ζ') (by norm_num)
        _ = ∫ ω, (1 / 2 : ℝ) * ∑ ζ' : BinSplitConfig d N k,
              ∑ y ∈ Finset.univ.filter (fun y ↦ projBinSplit y = ζ'),
                |Pω ω y - Q y| ∂avgEnvLaw d N := by
            rw [← integral_finsetSum Finset.univ hint_ζ', ← integral_const_mul]
        _ = ∫ ω, tvDistVec (Pω ω) Q ∂avgEnvLaw d N :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
              dsimp only
              rw [← Finset.sum_biUnion hdisj, ← hpart, tvDistVec_apply])
    let Sω : AvgEnv d N → ℝ := fun ω ↦ ∑ j : Fin k, ∑ v : Fin d → ZMod N,
      πu v * (etaKernel d N t (x₀ j) v ω / πu v - 1) ^ 2
    have hSω_nn : ∀ ω, 0 ≤ Sω ω := fun ω ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (torusUniform_pos v).le (sq_nonneg _)
    have hpt_ω : ∀ ω : AvgEnv d N,
        tvDistVec (Pω ω) Q ≤ Real.sqrt (Real.exp 1) * Real.sqrt (Sω ω) := fun ω ↦ by
      have hp : ∀ j : Fin k, IsProbDist (fun v ↦ etaKernel d N t (x₀ j) v ω) := fun j ↦
        ⟨fun v ↦ by
            dsimp only
            rw [etaKernel_def]; exact (isStochasticMatrix_etaTransition d N 0 t ω).nonneg _ _,
          by simp_rw [etaKernel_def]; exact (isStochasticMatrix_etaTransition d N 0 t ω).row_sum _⟩
      exact (tvDistVec_prod_le_sqrt_exp_sum_chiSq _ hp).trans_eq
        (Real.sqrt_mul (Real.exp_nonneg 1) (Sω ω))
    have htv_int : Integrable (fun ω ↦ tvDistVec (Pω ω) Q) (avgEnvLaw d N) := by
      simp_rw [tvDistVec_apply, Pω, etaKernel_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ (1 / 2 : ℝ) * ∑ y : Fin k → (Fin d → ZMod N),
          |(∏ j : Fin k, M (x₀ j) (y j)) - Q y|) (by fun_prop) 0 t
    have hS_sqrt_int : Integrable (fun ω ↦ Real.sqrt (Sω ω)) (avgEnvLaw d N) := by
      dsimp only [Sω]; simp_rw [etaKernel_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ Real.sqrt (∑ j : Fin k, ∑ v : Fin d → ZMod N,
          πu v * (M (x₀ j) v / πu v - 1) ^ 2)) (by fun_prop) 0 t
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        Integrable (fun ω ↦ ∑ v : Fin d → ZMod N,
          πu v * (etaKernel d N t (x₀ j) v ω / πu v - 1) ^ 2) (avgEnvLaw d N) := fun j _ ↦
      integrable_finsetSum _ fun v _ ↦ by
        simp_rw [etaKernel_def]
        exact (integrable_comp_etaTransition d N
          (F := fun M ↦ (M (x₀ j) v / πu v - 1) ^ 2) (by fun_prop) 0 t).const_mul _
    have hS_int : Integrable Sω (avgEnvLaw d N) := integrable_finsetSum Finset.univ hint_j
    have hES : ∫ ω, Sω ω ∂avgEnvLaw d N = (k : ℝ) * avgLpMoment d N 2 (Pi.single 0 1) t := by
      dsimp only [Sω]
      rw [integral_finsetSum Finset.univ hint_j]
      have hcoord : ∀ j : Fin k,
          (∫ ω, ∑ v : Fin d → ZMod N, πu v * (etaKernel d N t (x₀ j) v ω / πu v - 1) ^ 2
            ∂avgEnvLaw d N) = avgLpMoment d N 2 (Pi.single 0 1) t := fun j ↦ by
        rw [← avgLpMoment_pi_single_eq_zero d N (x₀ j) 2 t, avgLpMoment_def,
          integral_finsetSum Finset.univ fun v _ ↦ by
            simp_rw [etaKernel_def]
            exact (integrable_comp_etaTransition d N
              (F := fun M ↦ (M (x₀ j) v / πu v - 1) ^ 2) (by fun_prop) 0 t).const_mul _]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [πu]
        rw [etaProcess_pi_single, Real.rpow_two, sq_abs]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hjens : (∫ ω, Real.sqrt (Sω ω) ∂avgEnvLaw d N) ≤
        Real.sqrt ((k : ℝ) * avgLpMoment d N 2 (Pi.single 0 1) t) := by
      have hsq_eq : (fun ω ↦ (Real.sqrt (Sω ω)) ^ 2) = Sω :=
        funext fun ω ↦ Real.sq_sqrt (hSω_nn ω)
      have hj := sq_integral_le_integral_sq' (avgEnvLaw d N) hS_sqrt_int (by rwa [hsq_eq])
      rw [hsq_eq, hES] at hj
      exact Real.le_sqrt_of_sq_le hj
    calc
      tvDistVec (binSplitTransition d N k t (projBinSplit x₀)) πk
        ≤ ∫ ω, tvDistVec (Pω ω) Q ∂avgEnvLaw d N := htv_proj
      _ ≤ ∫ ω, Real.sqrt (Real.exp 1) * Real.sqrt (Sω ω) ∂avgEnvLaw d N :=
          integral_mono htv_int (hS_sqrt_int.const_mul _) hpt_ω
      _ = Real.sqrt (Real.exp 1) * ∫ ω, Real.sqrt (Sω ω) ∂avgEnvLaw d N :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (Real.exp 1) * Real.sqrt ((k : ℝ) * avgLpMoment d N 2 (Pi.single 0 1) t) :=
          mul_le_mul_of_nonneg_left hjens (Real.sqrt_nonneg _)
      _ = Bnd := by
          dsimp only [Bnd]
          rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_mul (Real.exp_nonneg 1), mul_assoc]
  refine Real.sSup_le (fun _ ⟨μ, hμ, hr⟩ ↦ ?_) hBnd_nn
  rw [hr, tvDistVec_apply]
  have hexp_diff : ∀ ζ' : BinSplitConfig d N k,
      (μ ᵥ* binSplitTransition d N k t) ζ' - πk ζ' =
        ∑ ζ₀ : BinSplitConfig d N k,
          μ ζ₀ * (binSplitTransition d N k t ζ₀ ζ' - πk ζ') := fun ζ' ↦ by
    simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hμ.sum_eq_one, one_mul]
  calc
    (1 / 2 : ℝ) * ∑ ζ' : BinSplitConfig d N k, |(μ ᵥ* binSplitTransition d N k t) ζ' - πk ζ'|
      ≤ (1 / 2 : ℝ) * ∑ ζ' : BinSplitConfig d N k, ∑ ζ₀ : BinSplitConfig d N k,
          μ ζ₀ * |binSplitTransition d N k t ζ₀ ζ' - πk ζ'| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ζ' _ ↦ by
          rw [hexp_diff ζ']
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun ζ₀ _ ↦ by
            rw [abs_mul, abs_of_nonneg (hμ.nonneg ζ₀)])) (by norm_num)
    _ = ∑ ζ₀ : BinSplitConfig d N k, μ ζ₀ * tvDistVec (binSplitTransition d N k t ζ₀) πk := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
        rw [tvDistVec_apply, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ ζ₀ : BinSplitConfig d N k, μ ζ₀ * Bnd :=
        Finset.sum_le_sum fun ζ₀ _ ↦ mul_le_mul_of_nonneg_left (hrow_le ζ₀) (hμ.nonneg ζ₀)
    _ = Bnd := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

end Papers.arxiv_2311_14176
end

