module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingming Jin, Jiongzhi Zheng, Kun He,
   "KD-Club: An Efficient Exact Algorithm with New Coloring-based Upper Bound for the Maximum
   k-Defective Clique Problem", arXiv:2308.07235, https://arxiv.org/abs/2308.07235. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2308_07235.Defs
public import Papers.arxiv_2308_07235.KDBB

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coloring-based Upper Bound (CLUB), Lemma 1, and Rules 3 and 4

This module formalizes Section 3.1 (`main.tex:346-373`), Section 3.2 (`main.tex:375-416`), and
the soundness of Rules 3 and 4 (`main.tex:604-606`) of `arXiv:2308.07235`.

## Main definitions

* `nonAdjPartition G S C i`: the subset $C_i = \{v \in C \mid |S \setminus N_G(v)| = i\}$ of
  candidates having exactly `i` non-neighbors in `S` (`main.tex:349`).
* `clubMissingLowerBound r t`: the function
  $\mathcal{N}(t) = c \cdot \frac{d(d+1)}{2} + (r - c) \cdot \frac{d(d-1)}{2}$ with
  $d = \lfloor t / r \rfloor$ and $c = t - r d$ (`main.tex:354`).
* `IsClubSub G k S C r sub`: predicate expressing that `sub : V → ℕ` assigns each vertex
  $v \in C_i$ ($0 \le i \le k$) to a block $I'_{i,j}$ of size $r_i$ (with a possibly smaller last
  block) so that $Sub(v) = i + j - 1$, and assigns $> k$ to vertices with $> k$ non-neighbors in
  `S` (`main.tex:378-387`).
* `IsSubOrdered C sub ordC`: `ordC` lists `C` without duplicates in nondecreasing `sub`-order
  (`main.tex:387`).
* `lbInc sub ordC t`: $LB_{inc}(ord(C), t) = \sum_{m=1}^t Sub(v_m)$ (`main.tex:387`).
* `clubFromOrd G k S sub ordC`: Equation (1) (`main.tex:412`),
  $CLUB_{G,k}(S) = |S| + \max\{i \le |C| \mid LB_{inc}(ord(C), i) \le k - |E(\overline{G}[S])|\}$.

## Main results

* `lemma1_indepPartition`, `lemma1_colorable`: **Lemma 1** (`main.tex:352-355`, `lemma-1`).
* `clubMissingLowerBound_anti_left`: monotonicity of $\mathcal{N}(r, t)$ in `r` (`main.tex:365`).
* `clubMissingLowerBound_block_diff`, `clubMissingLowerBound_eq_zero_of_le`: finite-difference
  identities of $\mathcal{N}(r, t)$ (`main.tex:381`).
* `clubFromOrd_invariance`: invariance of `lbInc` and `CLUB` across choices of block re-partition
  $I'_{i,j}$ and tie-breaking order $ord(C)$.
* `card_le_clubFromOrd`, `maxDefectiveCliqueSizeOn_le_clubFromOrd`: soundness of $CLUB_{G,k}(S)$.
* `clubFromOrd_mono_colorCount`: smaller color counts yield a tighter or equal CLUB bound
  (`main.tex:365`).
* `clubFromOrd_le_kdbbUBVertex`, `clubFromOrd_le_kdbbUBEdge`: CLUB dominates KDBB's vertex and
  edge upper bounds (`main.tex:255, 365`).
* `rule3_preserves_max`, `rule4_preserves_max`: soundness of **Rule 3** and **Rule 4**
  (`main.tex:604-606`).
-/

public section

namespace Papers.arxiv_2308_07235

open Finset SimpleGraph

section MissingLowerBound

/-- Lower bound $\mathcal{N}(t) = c \frac{d(d+1)}{2} + (r - c) \frac{d(d-1)}{2}$ on the number
of missing edges among `t` vertices drawn from a set partitioned into `r` independent sets,
where $d = \lfloor t / r \rfloor$ and $c = t - r d$ (`main.tex:354`, Lemma 1). -/
def clubMissingLowerBound (r t : ℕ) : ℕ :=
  let d := t / r
  let c := t - r * d
  c * (d * (d + 1) / 2) + (r - c) * (d * (d - 1) / 2)

/-- Explicit formula for `clubMissingLowerBound`. -/
theorem clubMissingLowerBound_eq (r t : ℕ) :
    clubMissingLowerBound r t =
      (t - r * (t / r)) * ((t / r) * (t / r + 1) / 2) +
        (r - (t - r * (t / r))) * ((t / r) * (t / r - 1) / 2) := by
  rfl

/-- $\mathcal{N}(0) = 0$. -/
@[simp]
theorem clubMissingLowerBound_zero (r : ℕ) : clubMissingLowerBound r 0 = 0 := by
  simp [clubMissingLowerBound]

/-- Integer doubling identity:
$2 \mathcal{N}(r, t) = r d (d - 1) + 2 c d$ for $r > 0$, $d = \lfloor t / r \rfloor$,
$c = t \bmod r$. -/
private theorem two_mul_clubMissingLowerBound_int {r : ℕ} (hr : 0 < r) (t : ℕ) :
    (2 * clubMissingLowerBound r t : ℤ) =
      (r : ℤ) * (t / r : ℕ) * ((t / r : ℕ) - 1) + 2 * (t % r : ℕ) * (t / r : ℕ) := by
  have hc_lt : t % r < r := Nat.mod_lt t hr
  have hsub : t - r * (t / r) = t % r := by
    have hdiv := Nat.div_add_mod t r
    omega
  have h1 : 2 ∣ (t / r) * (t / r + 1) := by
    rcases Nat.even_or_odd (t / r) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (m + m + 1), by rw [hm]; ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by rw [hm]; ring⟩
  have h2 : 2 ∣ (t / r) * (t / r - 1) := (Nat.even_mul_pred_self (t / r)).two_dvd
  have hmul : 2 * clubMissingLowerBound r t =
      (t % r) * ((t / r) * (t / r + 1)) + (r - t % r) * ((t / r) * (t / r - 1)) := by
    rw [clubMissingLowerBound_eq, hsub, Nat.mul_add]
    congr 1
    · rw [Nat.mul_left_comm, Nat.mul_div_cancel' h1]
    · rw [Nat.mul_left_comm, Nat.mul_div_cancel' h2]
  have hrc : ((r - t % r : ℕ) : ℤ) = (r : ℤ) - (t % r : ℕ) := Nat.cast_sub (le_of_lt hc_lt)
  have hd_prod : (((t / r) * (t / r - 1) : ℕ) : ℤ) = (t / r : ℕ) * ((t / r : ℕ) - 1) := by
    generalize t / r = d
    cases d with
    | zero => simp
    | succ k => simp [Nat.cast_add]
  have hcast : ((2 * clubMissingLowerBound r t : ℕ) : ℤ) =
      (((t % r) * ((t / r) * (t / r + 1)) + (r - t % r) * ((t / r) * (t / r - 1)) : ℕ) : ℤ) := by
    exact_mod_cast hmul
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    hrc, hd_prod] at hcast
  linarith

/-- Exact step recurrence: $\mathcal{N}(r, t + 1) = \mathcal{N}(r, t) + \lfloor t / r \rfloor$
for $r > 0$. -/
theorem clubMissingLowerBound_succ {r : ℕ} (hr : 0 < r) (t : ℕ) :
    clubMissingLowerBound r (t + 1) = clubMissingLowerBound r t + t / r := by
  have h1 := two_mul_clubMissingLowerBound_int hr t
  have h2 := two_mul_clubMissingLowerBound_int hr (t + 1)
  have hmod_lt : t % r < r := Nat.mod_lt t hr
  have hstep : (2 * clubMissingLowerBound r (t + 1) : ℤ) =
      (2 * clubMissingLowerBound r t : ℤ) + 2 * (t / r : ℕ) := by
    by_cases hlast : t % r + 1 = r
    · have hdm := Nat.div_add_mod t r
      have ht1 : t + 1 = r * (t / r + 1) := by nlinarith
      have hdiv : (t + 1) / r = t / r + 1 := by rw [ht1, Nat.mul_div_cancel_left _ hr]
      have hmod : (t + 1) % r = 0 := by rw [ht1, Nat.mul_mod_right]
      rw [hdiv, hmod, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h2
      have hrZ : (r : ℤ) = (t % r : ℕ) + 1 := by exact_mod_cast hlast.symm
      nlinarith
    · have hlt : t % r + 1 < r := by omega
      have hdm := Nat.div_add_mod t r
      have ht1 : t + 1 = r * (t / r) + (t % r + 1) := by omega
      have hdiv : (t + 1) / r = t / r := by
        rw [ht1, Nat.mul_add_div hr, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : (t + 1) % r = t % r + 1 := by
        rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod, Nat.cast_add, Nat.cast_one] at h2
      linarith
  have hstepZ : ((2 * clubMissingLowerBound r (t + 1) : ℕ) : ℤ) =
      ((2 * (clubMissingLowerBound r t + t / r) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Int.ofNat.inj hstepZ)

/-- Sum representation: $\mathcal{N}(r, t) = \sum_{m=0}^{t-1} \lfloor m / r \rfloor$ for
$r > 0$. -/
theorem clubMissingLowerBound_eq_sum_div {r : ℕ} (hr : 0 < r) (t : ℕ) :
    clubMissingLowerBound r t = ∑ m ∈ Finset.range t, m / r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [clubMissingLowerBound_succ hr t, Finset.sum_range_succ, ih]

/-- For $t \le r$, $\mathcal{N}(r, t) = 0$ (`main.tex:381`). -/
theorem clubMissingLowerBound_eq_zero_of_le {r t : ℕ} (hr : 0 < r) (ht : t ≤ r) :
    clubMissingLowerBound r t = 0 := by
  rw [clubMissingLowerBound_eq_sum_div hr]
  apply Finset.sum_eq_zero
  intro m hm
  exact Nat.div_eq_of_lt ((Finset.mem_range.mp hm).trans_le ht)

/-- Block finite-difference identity (`main.tex:381`):
$\mathcal{N}(r, j r + s + 1) - \mathcal{N}(r, j r + s) = j$ for $0 \le s < r$. -/
theorem clubMissingLowerBound_block_diff {r j s : ℕ} (hr : 0 < r) (hs : s < r) :
    clubMissingLowerBound r (j * r + s + 1) - clubMissingLowerBound r (j * r + s) = j := by
  rw [clubMissingLowerBound_succ hr (j * r + s), Nat.add_sub_cancel_left]
  rw [mul_comm j r, Nat.mul_add_div hr, Nat.div_eq_of_lt hs, add_zero]

/-- Monotonicity in the number of independent sets (`main.tex:365`): smaller `r` yields a larger
or equal missing-edge lower bound $\mathcal{N}(r, t)$. -/
theorem clubMissingLowerBound_anti_left {r₁ r₂ t : ℕ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    clubMissingLowerBound r₂ t ≤ clubMissingLowerBound r₁ t := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  rw [clubMissingLowerBound_eq_sum_div hr₂, clubMissingLowerBound_eq_sum_div hr₁]
  exact Finset.sum_le_sum fun m _ => Nat.div_le_div_left hle hr₁

/-- Discrete convexity (Turán) inequality underlying Lemma 1: for any `r > 0` nonnegative integers
$a_1, \dots, a_r$ summing to $t$, $\sum_j \binom{a_j}{2} \ge \mathcal{N}(r, t)$. -/
theorem clubMissingLowerBound_le_sum_choose_two {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) :
    clubMissingLowerBound r (∑ j : Fin r, a j) ≤ ∑ j : Fin r, (a j).choose 2 := by
  set t : ℕ := ∑ j : Fin r, a j
  set d : ℕ := t / r
  have h2N := two_mul_clubMissingLowerBound_int hr t
  have hdm : (t : ℤ) = (r : ℤ) * (d : ℤ) + (t % r : ℕ) := by
    exact_mod_cast (Nat.div_add_mod t r).symm
  have hsum_nonneg : (0 : ℤ) ≤ ∑ j : Fin r, ((a j : ℤ) - (d : ℤ)) * ((a j : ℤ) - (d : ℤ) - 1) := by
    apply Finset.sum_nonneg
    intro j _
    set z : ℤ := (a j : ℤ) - (d : ℤ)
    rcases le_or_gt z 0 with hz | hz
    · nlinarith
    · nlinarith [show (1 : ℤ) ≤ z by omega]
  have h2choose : ∀ n : ℕ, (2 * n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n
    have hnat : 2 * n.choose 2 = n * (n - 1) :=
      Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : ((2 * n.choose 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    have hrhs : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.cast_add]
    exact_mod_cast hcast.trans hrhs
  have hexpand : ∑ j : Fin r, ((a j : ℤ) - (d : ℤ)) * ((a j : ℤ) - (d : ℤ) - 1) =
      (∑ j : Fin r, (2 * (a j).choose 2 : ℤ)) - (2 * clubMissingLowerBound r t : ℤ) := by
    have hterm : ∀ j : Fin r,
        ((a j : ℤ) - (d : ℤ)) * ((a j : ℤ) - (d : ℤ) - 1) =
          (2 * (a j).choose 2 : ℤ) - 2 * (d : ℤ) * (a j : ℤ) + (d : ℤ) * ((d : ℤ) + 1) := by
      intro j
      rw [h2choose (a j)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htZ : ∑ j : Fin r, (a j : ℤ) = (t : ℤ) := by
      exact_mod_cast rfl
    rw [htZ, h2N]
    change _ = _ - ((r : ℤ) * (d : ℤ) * ((d : ℤ) - 1) + 2 * (t % r : ℕ) * (d : ℤ))
    nlinarith
  have h2leZ : (2 * clubMissingLowerBound r t : ℤ) ≤ ∑ j : Fin r, (2 * (a j).choose 2 : ℤ) := by
    linarith
  have h2leN : 2 * clubMissingLowerBound r t ≤ 2 * ∑ j : Fin r, (a j).choose 2 := by
    have hrhs : ∑ j : Fin r, (2 * (a j).choose 2 : ℤ) =
        ((2 * ∑ j : Fin r, (a j).choose 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      push_cast
      rfl
    exact_mod_cast (h2leZ.trans_eq hrhs)
  omega

end MissingLowerBound

section Lemma1

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Lemma 1** (`main.tex:352-355`), independent-set partition form:
if `C_i` is partitioned into `r` independent sets $I_1, \dots, I_r$, then any subset
$A \subseteq C_i$ with $1 \le |A|$ has at least $\mathcal{N}(r, |A|)$ missing edges between the
vertices of `A`. -/
theorem lemma1_indepPartition {C_i A : Finset V} {r : ℕ} (I : Fin r → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint I)
    (hcover : Finset.univ.biUnion I = C_i)
    (hindep : ∀ j : Fin r, G.IsIndepSet (I j : Set V))
    (hAC : A ⊆ C_i) (hA : 1 ≤ A.card) :
    clubMissingLowerBound r A.card ≤ missingEdgeCount G A := by
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have hCi : C_i = ∅ := by simpa using hcover.symm
    have hAe : A = ∅ := Finset.subset_empty.mp (hCi ▸ hAC)
    simp [hAe] at hA
  let f : Fin r → Finset V := fun j => A ∩ I j
  have hf_disj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint f := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact (hdisj hj₁ hj₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hf_sub : ∀ j ∈ (Finset.univ : Finset (Fin r)), f j ⊆ A := fun j _ =>
    Finset.inter_subset_left
  have hf_union : Finset.univ.biUnion f = A := by
    ext v
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨_, hvA, _⟩
      exact hvA
    · intro hvA
      have hvC : v ∈ Finset.univ.biUnion I := hcover.symm ▸ hAC hvA
      rcases Finset.mem_biUnion.mp hvC with ⟨j, _, hvIj⟩
      exact ⟨j, hvA, hvIj⟩
  have hsum_card : ∑ j : Fin r, (f j).card = A.card := by
    rw [← Finset.card_biUnion (fun j₁ hj₁ j₂ hj₂ hne => hf_disj hj₁ hj₂ hne), hf_union]
  have hmiss_part : ∀ j : Fin r, missingEdgeCount G (f j) = (f j).card.choose 2 := by
    intro j
    apply missingEdgeCount_of_isIndepSet
    exact (hindep j).mono (Finset.coe_subset.mpr Finset.inter_subset_right)
  calc clubMissingLowerBound r A.card
      = clubMissingLowerBound r (∑ j : Fin r, (f j).card) := by rw [hsum_card]
    _ ≤ ∑ j : Fin r, (f j).card.choose 2 :=
        clubMissingLowerBound_le_sum_choose_two hr (fun j => (f j).card)
    _ = ∑ j : Fin r, missingEdgeCount G (f j) := by
        refine Finset.sum_congr rfl fun j _ => (hmiss_part j).symm
    _ ≤ missingEdgeCount G A :=
        sum_missingEdgeCount_le_of_pairwiseDisjoint G Finset.univ f A hf_disj hf_sub

/-- **Lemma 1** (`main.tex:352-355`), coloring form: if the induced subgraph
$G[C_i]$ is `r`-colorable (`SimpleGraph.Colorable`), then any subset $A \subseteq C_i$ with
$1 \le |A|$ has at least $\mathcal{N}(r, |A|)$ missing edges. -/
theorem lemma1_colorable {C_i A : Finset V} {r : ℕ}
    (hcol : (G.induce (C_i : Set V)).Colorable r)
    (hAC : A ⊆ C_i) (hA : 1 ≤ A.card) :
    clubMissingLowerBound r A.card ≤ missingEdgeCount G A := by
  obtain ⟨col⟩ := hcol
  let I : Fin r → Finset V := fun j =>
    C_i.filter fun v => ∃ hv : v ∈ C_i, col ⟨v, hv⟩ = j
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint I := by
    intro j₁ _ j₂ _ hne
    change Disjoint (I j₁) (I j₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases (Finset.mem_filter.mp hv₁).2 with ⟨hvC, h1⟩
    rcases (Finset.mem_filter.mp hv₂).2 with ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hcover : Finset.univ.biUnion I = C_i := by
    ext v
    simp only [I, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hvC, _⟩
      exact hvC
    · intro hvC
      exact ⟨col ⟨v, hvC⟩, hvC, hvC, rfl⟩
  have hindep : ∀ j : Fin r, G.IsIndepSet (I j : Set V) := by
    intro j u hu w hw _ hadj
    rcases (Finset.mem_filter.mp hu).2 with ⟨huC, hu_eq⟩
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwC, hw_eq⟩
    have hvalid := col.valid (v := ⟨u, huC⟩) (w := ⟨w, hwC⟩) hadj
    exact hvalid (hu_eq.trans hw_eq.symm)
  exact lemma1_indepPartition G I hdisj hcover hindep hAC hA

/-- Extended Lemma 1 allowing `A` to be empty. -/
theorem lemma1_colorable_all {C_i A : Finset V} {r : ℕ}
    (hcol : (G.induce (C_i : Set V)).Colorable r) (hAC : A ⊆ C_i) :
    clubMissingLowerBound r A.card ≤ missingEdgeCount G A := by
  by_cases hA : A.card = 0
  · rw [hA, clubMissingLowerBound_zero]
    exact Nat.zero_le _
  · exact lemma1_colorable G hcol hAC (by omega)

end Lemma1

section ClubPartition

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The candidate subset $C_i = \{v \in C \mid |S \setminus N_G(v)| = i\}$ of vertices in `C`
having exactly `i` non-neighbors in `S` (`main.tex:349`). -/
def nonAdjPartition (S C : Finset V) (i : ℕ) : Finset V :=
  C.filter fun v => (nonAdjIn G S v).card = i

/-- Membership in `nonAdjPartition`. -/
theorem mem_nonAdjPartition {S C : Finset V} {i : ℕ} {v : V} :
    v ∈ nonAdjPartition G S C i ↔ v ∈ C ∧ (nonAdjIn G S v).card = i := by
  simp [nonAdjPartition]

/-- `nonAdjPartition G S C i` is a subset of `C`. -/
theorem nonAdjPartition_subset (S C : Finset V) (i : ℕ) : nonAdjPartition G S C i ⊆ C :=
  Finset.filter_subset _ C

/-- The subsets $C_0, C_1, \dots$ are pairwise disjoint. -/
theorem pairwiseDisjoint_nonAdjPartition (S C : Finset V) (I : Finset ℕ) :
    (I : Set ℕ).PairwiseDisjoint (nonAdjPartition G S C) := by
  intro i _ j _ hne
  change Disjoint (nonAdjPartition G S C i) (nonAdjPartition G S C j)
  rw [Finset.disjoint_left]
  intro v hi hj
  exact hne (((mem_nonAdjPartition G).mp hi).2.symm.trans ((mem_nonAdjPartition G).mp hj).2)

/-- Block-repartition structure (`main.tex:378-387`): `sub : V → ℕ` arises from partitioning each
$C_i$ ($0 \le i \le k$) into blocks $I'_{i,1}, \dots, I'_{i,m_i}$ of size $r_i$ (with the last
block of size $|C_i| \bmod r_i$ when nonzero) and setting $Sub(v) = i + j - 1$ for
$v \in I'_{i,j}$, while assigning $> k$ to any $v \in C$ having $> k$ non-neighbors in `S`. -/
structure IsClubSub (k : ℕ) (S C : Finset V) (r : ℕ → ℕ) (sub : V → ℕ) : Prop where
  /-- Every nonempty partition class $C_i$ ($i \le k$) receives a positive color count $r_i$. -/
  pos_of_nonempty : ∀ i ≤ k, (nonAdjPartition G S C i).Nonempty → 0 < r i
  /-- On each $C_i$ ($i \le k$), the value distribution of `sub` matches
  $m \mapsto i + \lfloor m / r_i \rfloor$. -/
  card_filter_eq : ∀ i ≤ k, ∀ l : ℕ,
    ((nonAdjPartition G S C i).filter fun v => sub v = l).card =
      ((Finset.range (nonAdjPartition G S C i).card).filter fun m => i + m / r i = l).card
  /-- Any candidate vertex with more than `k` non-neighbors in `S` receives `sub v > k`. -/
  gt_of_nonAdj_gt : ∀ v ∈ C, k < (nonAdjIn G S v).card → k < sub v

/-- Lower bound $LB_{inc}(ord(C), t) = \sum_{m=1}^t Sub(v_m)$ on the increased missing edges when
adding `t` vertices from `C` to `S` (`main.tex:387`). -/
def lbInc (sub : V → ℕ) (ordC : List V) (t : ℕ) : ℕ :=
  ((ordC.take t).map sub).sum

/-- Explicit expansion of `lbInc`. -/
theorem lbInc_eq (sub : V → ℕ) (ordC : List V) (t : ℕ) :
    lbInc sub ordC t = ((ordC.take t).map sub).sum := by
  rfl

/-- Every vertex in `C_i` ($i \le k$) has `sub v ≥ i` under `IsClubSub`. -/
theorem le_sub_of_mem_nonAdjPartition {k : ℕ} {S C : Finset V} {r : ℕ → ℕ} {sub : V → ℕ}
    (hsub : IsClubSub G k S C r sub) {i : ℕ} (hi : i ≤ k) {v : V}
    (hv : v ∈ nonAdjPartition G S C i) : i ≤ sub v := by
  have hpos : 0 < ((nonAdjPartition G S C i).filter fun w => sub w = sub v).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  rw [hsub.card_filter_eq i hi (sub v)] at hpos
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  have heq : i + m / r i = sub v := (Finset.mem_filter.mp hm).2
  exact heq ▸ Nat.le_add_right i (m / r i)

/-- Every vertex `v ∈ C` satisfies `sub v ≥ 1` whenever `v` has at least one non-neighbor in `S`. -/
theorem one_le_sub_of_nonAdj_pos {k : ℕ} {S C : Finset V} {r : ℕ → ℕ} {sub : V → ℕ}
    (hsub : IsClubSub G k S C r sub) {v : V} (hv : v ∈ C) (hpos : 0 < (nonAdjIn G S v).card) :
    1 ≤ sub v := by
  set i := (nonAdjIn G S v).card
  by_cases hi : i ≤ k
  · have hvCi : v ∈ nonAdjPartition G S C i := (mem_nonAdjPartition G).mpr ⟨hv, rfl⟩
    have hle := le_sub_of_mem_nonAdjPartition G hsub hi hvCi
    omega
  · have hgt := hsub.gt_of_nonAdj_gt v hv (by omega)
    omega

end ClubPartition

section ClubDefinition

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `ordC` is a duplicate-free ordering of `C` sorted nondecreasingly by `sub`
(`main.tex:387`: $ord(C) = \{v_1, \dots, v_{|C|}\}$ with $Sub(v_i) \le Sub(v_j)$ for $i < j$). -/
structure IsSubOrdered (C : Finset V) (sub : V → ℕ) (ordC : List V) : Prop where
  /-- The vertex list contains no duplicates. -/
  nodup : ordC.Nodup
  /-- The vertex list contains exactly the elements of `C`. -/
  toFinset_eq : ordC.toFinset = C
  /-- The mapped `sub` values are nondecreasing. -/
  pairwise_le : (ordC.map sub).Pairwise (· ≤ ·)

/-- Equation (1) (`main.tex:412`):
$CLUB_{G,k}(S) = |S| + \max\{i \le |C| \mid LB_{inc}(ord(C), i) \le k - |E(\overline{G}[S])|\}$. -/
def clubFromOrd (k : ℕ) (S : Finset V) (sub : V → ℕ) (ordC : List V) : ℕ :=
  S.card +
    ((Finset.range (ordC.length + 1)).filter fun t =>
      lbInc sub ordC t ≤ k - missingEdgeCount G S).sup id

/-- Explicit expansion of `clubFromOrd`. -/
theorem clubFromOrd_eq (k : ℕ) (S : Finset V) (sub : V → ℕ) (ordC : List V) :
    clubFromOrd G k S sub ordC =
      S.card +
        ((Finset.range (ordC.length + 1)).filter fun t =>
          lbInc sub ordC t ≤ k - missingEdgeCount G S).sup id := by
  rfl

/-- In any sorted list of natural numbers, the prefix sum of length `M.length` is at most the sum
of any sublist `M`. -/
private theorem sum_take_le_sum_of_sublist_of_sorted :
    ∀ {M L : List ℕ}, List.Sublist M L → L.Pairwise (· ≤ ·) → (L.take M.length).sum ≤ M.sum
  | _, _, List.Sublist.slnil, _ => by simp
  | M, a :: L, List.Sublist.cons _ hsub, hpw => by
    have hpwL : L.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have haL : ∀ x ∈ L, a ≤ x := (List.pairwise_cons.mp hpw).1
    have ih := sum_take_le_sum_of_sublist_of_sorted hsub hpwL
    cases M with
    | nil => simp
    | cons x M' =>
      have hlen : M'.length < L.length := by
        have := hsub.length_le
        simp only [List.length_cons] at this
        omega
      have htake : (L.take (M'.length + 1)).sum = (L.take M'.length).sum + L[M'.length] := by
        rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton]
      have ha_le : a ≤ L[M'.length] := haL _ (List.getElem_mem hlen)
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons] at ih ⊢
      omega
  | _ :: M', a :: L, List.Sublist.cons_cons _ hsub, hpw => by
    have hpwL : L.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have ih := sum_take_le_sum_of_sublist_of_sorted hsub hpwL
    simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
    omega

/-- Two sorted lists of natural numbers with the same element counts are equal. -/
private theorem eq_of_sorted_of_count_eq {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· ≤ ·)) (h₂ : L₂.Pairwise (· ≤ ·))
    (hcnt : ∀ x : ℕ, L₁.count x = L₂.count x) : L₁ = L₂ := by
  have hperm : L₁.Perm L₂ := List.perm_iff_count.mpr hcnt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h₁ h₂

/-- `List.count` of `l` in `L.map sub` equals the cardinality of the filtered `Finset` when `L`
is duplicate-free. -/
private theorem count_map_eq_card_filter {L : List V} (hnd : L.Nodup) (sub : V → ℕ) (l : ℕ) :
    (L.map sub).count l = (L.toFinset.filter fun v => sub v = l).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hndL⟩
    have ha' : a ∉ L.toFinset := by simpa using ha
    rw [List.map_cons, List.count_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases h : sub a = l
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
        Finset.card_insert_of_notMem (by simp [ha']), ih hndL]
      simp [h]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ih hndL]
      simp [beq_eq_false_iff_ne.mpr h]

/-- The `sub`-sum over `B ⊆ C` is at least $LB_{inc}(ord(C), |B|)$. -/
theorem lbInc_le_sum_of_subset {C B : Finset V} {sub : V → ℕ} {ordC : List V}
    (hord : IsSubOrdered C sub ordC) (hBC : B ⊆ C) :
    lbInc sub ordC B.card ≤ ∑ v ∈ B, sub v := by
  rcases hord with ⟨hnd, htoF, hpw⟩
  let subL := ordC.filter fun v => decide (v ∈ B)
  have hsubL_sub : List.Sublist subL ordC := List.filter_sublist
  have hsubL_nd : subL.Nodup := hnd.filter _
  have hsubL_toF : subL.toFinset = B := by
    ext v
    simp only [subL, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hv
      exact ⟨(List.mem_toFinset.mp (htoF.symm ▸ hBC hv)), hv⟩
  have hsubL_len : subL.length = B.card := by
    rw [← hsubL_toF, List.toFinset_card_of_nodup hsubL_nd]
  have hsum_eq : (subL.map sub).sum = ∑ v ∈ B, sub v := by
    rw [← hsubL_toF, List.sum_toFinset _ hsubL_nd]
  have hsub_map : List.Sublist (subL.map sub) (ordC.map sub) := hsubL_sub.map sub
  have hle := sum_take_le_sum_of_sublist_of_sorted hsub_map hpw
  rw [List.length_map, hsubL_len, hsum_eq] at hle
  unfold lbInc
  rw [List.map_take]
  exact hle

/-- Invariance of `clubFromOrd`: `CLUB_{G,k}(S)` is independent of the choice of block
re-partition `sub` (satisfying `IsClubSub`) and tie-breaking ordering `ordC` (satisfying
`IsSubOrdered`). -/
theorem clubFromOrd_invariance {k : ℕ} {S C : Finset V} {r : ℕ → ℕ}
    {sub₁ sub₂ : V → ℕ} {ord₁ ord₂ : List V}
    (hsub₁ : IsClubSub G k S C r sub₁) (hsub₂ : IsClubSub G k S C r sub₂)
    (hord₁ : IsSubOrdered C sub₁ ord₁) (hord₂ : IsSubOrdered C sub₂ ord₂) :
    clubFromOrd G k S sub₁ ord₁ = clubFromOrd G k S sub₂ ord₂ := by
  have hcount_le : ∀ l ≤ k, (ord₁.map sub₁).count l = (ord₂.map sub₂).count l := by
    intro l hl
    rw [count_map_eq_card_filter hord₁.nodup, count_map_eq_card_filter hord₂.nodup,
      hord₁.toFinset_eq, hord₂.toFinset_eq]
    have hsplit : ∀ sub : V → ℕ, IsClubSub G k S C r sub →
        (C.filter fun v => sub v = l) =
          (Finset.range (k + 1)).biUnion
            fun i => (nonAdjPartition G S C i).filter fun v => sub v = l := by
      intro sub hsub
      ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_nonAdjPartition]
      constructor
      · rintro ⟨hvC, hvl⟩
        have hle : (nonAdjIn G S v).card ≤ k := by
          by_contra hgt
          have := hsub.gt_of_nonAdj_gt v hvC (by omega)
          omega
        exact ⟨(nonAdjIn G S v).card, by omega, ⟨hvC, rfl⟩, hvl⟩
      · rintro ⟨_, _, ⟨hvC, _⟩, hvl⟩
        exact ⟨hvC, hvl⟩
    rw [hsplit sub₁ hsub₁, hsplit sub₂ hsub₂]
    have hpd : ∀ sub : V → ℕ,
        ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
          fun i => (nonAdjPartition G S C i).filter fun v => sub v = l := by
      intro sub i hi j hj hne
      exact (pairwiseDisjoint_nonAdjPartition G S C (Finset.range (k + 1)) hi hj hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_biUnion (fun i hi j hj hne => hpd sub₁ hi hj hne),
      Finset.card_biUnion (fun i hi j hj hne => hpd sub₂ hi hj hne)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hsub₁.card_filter_eq i hik l, hsub₂.card_filter_eq i hik l]
  let L₁ := (ord₁.map sub₁).filter fun x => decide (x ≤ k)
  let L₂ := (ord₂.map sub₂).filter fun x => decide (x ≤ k)
  have hL_eq : L₁ = L₂ := by
    have hcf : ∀ (M : List ℕ) (x : ℕ),
        (M.filter fun y => decide (y ≤ k)).count x = if x ≤ k then M.count x else 0 := by
      intro M x
      induction M with
      | nil => simp
      | cons a M ih =>
        rw [List.filter_cons]
        by_cases ha : a ≤ k
        · simp only [decide_eq_true ha, ↓reduceIte, List.count_cons, ih]
          by_cases hax : a = x
          · subst hax; simp [ha]
          · have hne : (a == x) = false := beq_eq_false_iff_ne.mpr hax
            simp [hne]
        · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
          by_cases hax : a = x
          · subst hax; simp [ha]
          · have hne : (a == x) = false := beq_eq_false_iff_ne.mpr hax
            simp [hne]
    apply eq_of_sorted_of_count_eq (hord₁.pairwise_le.filter _) (hord₂.pairwise_le.filter _)
    intro x
    rw [hcf, hcf]
    split_ifs with hx
    · exact hcount_le x hx
    · rfl
  have hprefix : ∀ (sub : V → ℕ) (ord : List V), IsSubOrdered C sub ord →
      (ord.map sub).take ((ord.map sub).filter fun x => decide (x ≤ k)).length =
        (ord.map sub).filter fun x => decide (x ≤ k) := by
    intro sub ord hord
    have hpw := hord.pairwise_le
    generalize hM : ord.map sub = M at hpw ⊢
    clear hM hord
    induction M with
    | nil => simp
    | cons a M ih =>
      rcases List.pairwise_cons.mp hpw with ⟨haM, hpwM⟩
      by_cases ha : a ≤ k
      · simp [ha, ih hpwM]
      · have hall : ∀ x ∈ M, ¬(x ≤ k) := fun x hx hxk => ha (le_trans (haM x hx) hxk)
        have hf : (a :: M).filter (fun x => decide (x ≤ k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxM
          · simp [ha]
          · simp [hall x hxM]
        simp [hf]
  have hbad : ∀ (sub : V → ℕ) (ord : List V), IsSubOrdered C sub ord →
      ∀ t, ((ord.map sub).filter fun x => decide (x ≤ k)).length < t → t ≤ ord.length →
        k < lbInc sub ord t := by
    intro sub ord hord t hgt hle
    let p := ((ord.map sub).filter fun x => decide (x ≤ k)).length
    have hpref := hprefix sub ord hord
    have hp_lt : p < (ord.map sub).length := by
      rw [List.length_map]
      omega
    have hnotle : ¬((ord.map sub)[p] ≤ k) := by
      intro hle_k
      have hcnt_take : ((ord.map sub).take (p + 1)).filter (fun x => decide (x ≤ k)) =
          ((ord.map sub).take p).filter (fun x => decide (x ≤ k)) ++ [(ord.map sub)[p]] := by
        rw [List.take_succ_eq_append_getElem hp_lt, List.filter_append]
        have hd : decide ((ord.map sub)[p] ≤ k) = true := decide_eq_true hle_k
        rw [List.filter_cons, hd]
        simp
      have hsub_len : (((ord.map sub).take (p + 1)).filter (fun x => decide (x ≤ k))).length ≤ p :=
        (List.Sublist.filter _ (List.take_sublist _ _)).length_le
      have hpref_filt : ((ord.map sub).take p).filter (fun x => decide (x ≤ k)) =
          (ord.map sub).filter (fun x => decide (x ≤ k)) := by
        rw [hpref, List.filter_eq_self.mpr]
        intro x hx
        exact (List.mem_filter.mp hx).2
      rw [hcnt_take, hpref_filt, List.length_append, List.length_singleton] at hsub_len
      omega
    have hmem : (ord.map sub)[p] ∈ (ord.map sub).take t := by
      rw [List.mem_iff_getElem]
      refine ⟨p, ?_, ?_⟩
      · rw [List.length_take, List.length_map]
        omega
      · rw [List.getElem_take]
    have hle_sum : (ord.map sub)[p] ≤ ((ord.map sub).take t).sum := List.le_sum_of_mem hmem
    unfold lbInc
    rw [List.map_take]
    omega
  have hlen_eq : ord₁.length = ord₂.length := by
    rw [← List.toFinset_card_of_nodup hord₁.nodup, hord₁.toFinset_eq, ← hord₂.toFinset_eq,
      List.toFinset_card_of_nodup hord₂.nodup]
  unfold clubFromOrd
  congr 1
  rw [hlen_eq]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ht => ?_
  have ht₁ : t ≤ ord₁.length := by omega
  have ht₂ : t ≤ ord₂.length := by omega
  by_cases htp : t ≤ L₁.length
  · have htp₂ : t ≤ L₂.length := hL_eq ▸ htp
    have hpref₁ : (ord₁.map sub₁).take L₁.length = L₁ := hprefix sub₁ ord₁ hord₁
    have hpref₂ : (ord₂.map sub₂).take L₂.length = L₂ := hprefix sub₂ ord₂ hord₂
    have heq₁ : (ord₁.map sub₁).take t = L₁.take t := by
      rw [← hpref₁, List.take_take, Nat.min_eq_left htp]
    have heq₂ : (ord₂.map sub₂).take t = L₂.take t := by
      rw [← hpref₂, List.take_take, Nat.min_eq_left htp₂]
    have hlb : lbInc sub₁ ord₁ t = lbInc sub₂ ord₂ t := by
      unfold lbInc
      rw [List.map_take, List.map_take, heq₁, heq₂, hL_eq]
    rw [hlb]
  · have hgt₁ : L₁.length < t := by omega
    have hgt₂ : L₂.length < t := by rw [← hL_eq]; exact hgt₁
    have hb₁ := hbad sub₁ ord₁ hord₁ t hgt₁ ht₁
    have hb₂ := hbad sub₂ ord₂ hord₂ t hgt₂ ht₂
    have h1 : ¬(lbInc sub₁ ord₁ t ≤ k - missingEdgeCount G S) := by omega
    have h2 : ¬(lbInc sub₂ ord₂ t ≤ k - missingEdgeCount G S) := by omega
    exact iff_of_false h1 h2

/-- Existence of a subset $B_i \subseteq C_i$ of size $t_i \le |C_i|$ whose `sub`-sum equals
$i t_i + \mathcal{N}(r_i, t_i)$. -/
private theorem exists_subset_sum_sub_eq {k : ℕ} {S C : Finset V} {r : ℕ → ℕ} {sub : V → ℕ}
    {ordC : List V} (hsub : IsClubSub G k S C r sub) (hord : IsSubOrdered C sub ordC)
    {i : ℕ} (hi : i ≤ k) {t : ℕ} (ht : t ≤ (nonAdjPartition G S C i).card) :
    ∃ B ⊆ nonAdjPartition G S C i, B.card = t ∧
      ∑ v ∈ B, sub v = i * t + clubMissingLowerBound (r i) t := by
  let Ci := nonAdjPartition G S C i
  by_cases hCi : Ci.Nonempty
  · have hri : 0 < r i := hsub.pos_of_nonempty i hi hCi
    let ord_i := ordC.filter fun v => decide (v ∈ Ci)
    have hnd_i : ord_i.Nodup := hord.nodup.filter _
    have htoF_i : ord_i.toFinset = Ci := by
      ext v
      simp only [ord_i, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hv =>
        ⟨List.mem_toFinset.mp (hord.toFinset_eq.symm ▸ nonAdjPartition_subset G S C i hv), hv⟩⟩
    have hpw_i : (ord_i.map sub).Pairwise (· ≤ ·) :=
      hord.pairwise_le.sublist (List.filter_sublist.map sub)
    let refL : List ℕ := (List.range Ci.card).map fun m => i + m / r i
    have hpw_ref : refL.Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {a b} hab => ?_
      exact Nat.add_le_add_left (Nat.div_le_div_right (le_of_lt hab)) i
    have hmap_eq : ord_i.map sub = refL := by
      apply eq_of_sorted_of_count_eq hpw_i hpw_ref
      intro l
      rw [count_map_eq_card_filter hnd_i, htoF_i, hsub.card_filter_eq i hi l]
      rw [count_map_eq_card_filter List.nodup_range]
      congr 1
      ext m
      simp [Ci]
    let B := (ord_i.take t).toFinset
    have hlen_i : ord_i.length = Ci.card := by
      rw [← htoF_i, List.toFinset_card_of_nodup hnd_i]
    have htake_nd : (ord_i.take t).Nodup := hnd_i.sublist (List.take_sublist t ord_i)
    have hBsub : B ⊆ Ci := by
      intro v hv
      rw [← htoF_i]
      exact List.mem_toFinset.mpr ((List.take_sublist t ord_i).subset (List.mem_toFinset.mp hv))
    have hBcard : B.card = t := by
      rw [List.toFinset_card_of_nodup htake_nd, List.length_take, hlen_i, Nat.min_eq_left ht]
    have hBsum : ∑ v ∈ B, sub v = i * t + clubMissingLowerBound (r i) t := by
      rw [List.sum_toFinset _ htake_nd, List.map_take, hmap_eq]
      have htCi : t ≤ Ci.card := ht
      have htake_ref : refL.take t = (List.range t).map fun m => i + m / r i := by
        simp only [refL, ← List.map_take, List.take_range, Nat.min_eq_left htCi]
      rw [htake_ref, clubMissingLowerBound_eq_sum_div hri]
      have hsum_range : ((List.range t).map fun m => i + m / r i).sum =
          ∑ m ∈ Finset.range t, (i + m / r i) := by
        rw [← List.sum_toFinset _ List.nodup_range]
        congr 1
        ext m
        simp
      rw [hsum_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_comm t i]
    exact ⟨B, hBsub, hBcard, hBsum⟩
  · have hCi_empty : Ci = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCi
    have ht0 : t = 0 := by
      have : t ≤ Ci.card := ht
      rw [hCi_empty, Finset.card_empty] at this
      omega
    subst ht0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩

/-- **Main Soundness Theorem of CLUB** (`main.tex:387-415`, Equation (1)):
if `S` is a $k$-defective clique, every $G[C_i]$ ($0 \le i \le k$) is `r i`-colorable, `sub`
satisfies `IsClubSub`, and `ordC` satisfies `IsSubOrdered`, then every $k$-defective clique $T$
with $S \subseteq T \subseteq S \cup C$ satisfies $|T| \le CLUB_{G,k}(S)$. -/
theorem card_le_clubFromOrd {k : ℕ} {S C T : Finset V} {r : ℕ → ℕ}
    {sub : V → ℕ} {ordC : List V}
    (hcol : ∀ i ≤ k, (G.induce (nonAdjPartition G S C i : Set V)).Colorable (r i))
    (hsub : IsClubSub G k S C r sub)
    (hord : IsSubOrdered C sub ordC)
    (hST : S ⊆ T) (hTsub : T ⊆ S ∪ C) (hT : IsKDefectiveClique G k T) :
    T.card ≤ clubFromOrd G k S sub ordC := by
  let A := T \ S
  have hdisjSA : Disjoint S A := Finset.disjoint_sdiff
  have hunion : S ∪ A = T := Finset.union_sdiff_of_subset hST
  have hAC : A ⊆ C := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvT, hvS⟩
    exact (Finset.mem_union.mp (hTsub hvT)).resolve_left hvS
  have hA_le_k : ∀ v ∈ A, (nonAdjIn G S v).card ≤ k := by
    intro v hvA
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hvA).2
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hvA).1
    have hins_sub : insert v S ⊆ T := Finset.insert_subset hvT hST
    have hmiss_le : missingEdgeCount G (insert v S) ≤ k :=
      (missingEdgeCount_le_of_subset G hins_sub).trans ((isKDefectiveClique_iff G k T).mp hT)
    rw [missingEdgeCount_insert G hvS] at hmiss_le
    omega
  let A_i : ℕ → Finset V := fun i => A ∩ nonAdjPartition G S C i
  have hAi_disj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint A_i := by
    intro i hi j hj hne
    exact (pairwiseDisjoint_nonAdjPartition G S C (Finset.range (k + 1)) hi hj hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hAi_union : (Finset.range (k + 1)).biUnion A_i = A := by
    ext v
    simp only [A_i, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, mem_nonAdjPartition]
    constructor
    · rintro ⟨_, _, hvA, _, _⟩
      exact hvA
    · intro hvA
      exact ⟨(nonAdjIn G S v).card, Nat.lt_succ_of_le (hA_le_k v hvA), hvA, hAC hvA, rfl⟩
  have hA_card : A.card = ∑ i ∈ Finset.range (k + 1), (A_i i).card := by
    rw [← hAi_union, Finset.card_biUnion (fun i hi j hj hne => hAi_disj hi hj hne)]
  have hsum_cross : ∑ v ∈ A, (nonAdjIn G S v).card =
      ∑ i ∈ Finset.range (k + 1), i * (A_i i).card := by
    rw [← hAi_union, Finset.sum_biUnion (fun i hi j hj hne => hAi_disj hi hj hne)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∀ v ∈ A_i i, (nonAdjIn G S v).card = i := fun v hv =>
      ((mem_nonAdjPartition G).mp (Finset.mem_inter.mp hv).2).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_inner : ∑ i ∈ Finset.range (k + 1), clubMissingLowerBound (r i) (A_i i).card ≤
      missingEdgeCount G A := by
    calc ∑ i ∈ Finset.range (k + 1), clubMissingLowerBound (r i) (A_i i).card
        ≤ ∑ i ∈ Finset.range (k + 1), missingEdgeCount G (A_i i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact lemma1_colorable_all G (hcol i hik) Finset.inter_subset_right
      _ ≤ missingEdgeCount G A :=
          sum_missingEdgeCount_le_of_pairwiseDisjoint G (Finset.range (k + 1)) A_i A hAi_disj
            (fun i _ => Finset.inter_subset_left)
  have hmiss := missingEdgeCount_union G hdisjSA
  rw [hunion] at hmiss
  have hTmiss : missingEdgeCount G T ≤ k := (isKDefectiveClique_iff G k T).mp hT
  have hbudget : ∑ i ∈ Finset.range (k + 1),
      (i * (A_i i).card + clubMissingLowerBound (r i) (A_i i).card) ≤
        k - missingEdgeCount G S := by
    rw [Finset.sum_add_distrib]
    omega
  have hchoose : ∀ i ∈ Finset.range (k + 1),
      ∃ B ⊆ nonAdjPartition G S C i, B.card = (A_i i).card ∧
        ∑ v ∈ B, sub v = i * (A_i i).card + clubMissingLowerBound (r i) (A_i i).card := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact exists_subset_sum_sub_eq G hsub hord hik (Finset.card_le_card Finset.inter_subset_right)
  classical
  let B_i : ℕ → Finset V := fun i =>
    if hi : i ∈ Finset.range (k + 1) then (hchoose i hi).choose else ∅
  have hBi_sub : ∀ i ∈ Finset.range (k + 1), B_i i ⊆ nonAdjPartition G S C i := by
    intro i hi
    simp only [B_i, hi, ↓reduceDIte]
    exact (hchoose i hi).choose_spec.1
  have hBi_card : ∀ i ∈ Finset.range (k + 1), (B_i i).card = (A_i i).card := by
    intro i hi
    simp only [B_i, hi, ↓reduceDIte]
    exact (hchoose i hi).choose_spec.2.1
  have hBi_sum : ∀ i ∈ Finset.range (k + 1),
      ∑ v ∈ B_i i, sub v = i * (A_i i).card + clubMissingLowerBound (r i) (A_i i).card := by
    intro i hi
    simp only [B_i, hi, ↓reduceDIte]
    exact (hchoose i hi).choose_spec.2.2
  have hBi_disj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint B_i := by
    intro i hi j hj hne
    exact (pairwiseDisjoint_nonAdjPartition G S C (Finset.range (k + 1)) hi hj hne).mono
      (hBi_sub i hi) (hBi_sub j hj)
  let B := (Finset.range (k + 1)).biUnion B_i
  have hBsubC : B ⊆ C :=
    Finset.biUnion_subset.mpr fun i hi => (hBi_sub i hi).trans (nonAdjPartition_subset G S C i)
  have hBcard : B.card = A.card := by
    rw [Finset.card_biUnion (fun i hi j hj hne => hBi_disj hi hj hne), hA_card]
    exact Finset.sum_congr rfl hBi_card
  have hBsum : ∑ v ∈ B, sub v ≤ k - missingEdgeCount G S := by
    rw [Finset.sum_biUnion (fun i hi j hj hne => hBi_disj hi hj hne),
      Finset.sum_congr rfl hBi_sum]
    exact hbudget
  have hlb_le : lbInc sub ordC A.card ≤ k - missingEdgeCount G S := by
    rw [← hBcard]
    exact (lbInc_le_sum_of_subset hord hBsubC).trans hBsum
  have hA_le_len : A.card ≤ ordC.length := by
    rw [← List.toFinset_card_of_nodup hord.nodup, hord.toFinset_eq]
    exact Finset.card_le_card hAC
  have hmem_filt : A.card ∈ (Finset.range (ordC.length + 1)).filter
      fun t => lbInc sub ordC t ≤ k - missingEdgeCount G S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hA_le_len), hlb_le⟩
  have hle_sup : A.card ≤ ((Finset.range (ordC.length + 1)).filter
      fun t => lbInc sub ordC t ≤ k - missingEdgeCount G S).sup id :=
    Finset.le_sup (f := id) hmem_filt
  have hTcard : T.card = S.card + A.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisjSA]
  unfold clubFromOrd
  omega

/-- CLUB upper-bounds $\omega_{G[U],k}(S)$ with candidate set $C = U \setminus S$. -/
theorem maxDefectiveCliqueSizeOn_le_clubFromOrd {k : ℕ} {U S : Finset V} {r : ℕ → ℕ}
    {sub : V → ℕ} {ordC : List V}
    (hcol : ∀ i ≤ k, (G.induce (nonAdjPartition G S (U \ S) i : Set V)).Colorable (r i))
    (hsub : IsClubSub G k S (U \ S) r sub)
    (hord : IsSubOrdered (U \ S) sub ordC) :
    maxDefectiveCliqueSizeOn G k U S ≤ clubFromOrd G k S sub ordC := by
  rw [maxDefectiveCliqueSizeOn_le_iff]
  intro T hTU hST hT
  refine card_le_clubFromOrd G hcol hsub hord hST ?_ hT
  intro w hw
  by_cases h : w ∈ S
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hTU hw, h⟩)

/-- **Monotonicity of CLUB in the color counts** (`main.tex:365`): using fewer colors
($r_1(i) \le r_2(i)$ on every nonempty $C_i$) yields a tighter or equal CLUB upper bound. -/
theorem clubFromOrd_mono_colorCount {k : ℕ} {S C : Finset V} {r₁ r₂ : ℕ → ℕ}
    {sub₁ sub₂ : V → ℕ} {ord₁ ord₂ : List V}
    (hle : ∀ i ≤ k, (nonAdjPartition G S C i).Nonempty → r₁ i ≤ r₂ i)
    (hsub₁ : IsClubSub G k S C r₁ sub₁) (hsub₂ : IsClubSub G k S C r₂ sub₂)
    (hord₁ : IsSubOrdered C sub₁ ord₁) (hord₂ : IsSubOrdered C sub₂ ord₂) :
    clubFromOrd G k S sub₁ ord₁ ≤ clubFromOrd G k S sub₂ ord₂ := by
  have hlen_eq : ord₁.length = ord₂.length := by
    rw [← List.toFinset_card_of_nodup hord₁.nodup, hord₁.toFinset_eq, ← hord₂.toFinset_eq,
      List.toFinset_card_of_nodup hord₂.nodup]
  unfold clubFromOrd
  apply Nat.add_le_add_left
  rw [Finset.sup_le_iff]
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨ht_rng, hlb₁⟩
  have ht_le : t ≤ ord₁.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
  let D := (ord₁.take t).toFinset
  have hD_nd : (ord₁.take t).Nodup := hord₁.nodup.sublist (List.take_sublist t ord₁)
  have hD_card : D.card = t := by
    rw [List.toFinset_card_of_nodup hD_nd, List.length_take, Nat.min_eq_left ht_le]
  have hD_sub : D ⊆ C := by
    intro v hv
    rw [← hord₁.toFinset_eq]
    exact List.mem_toFinset.mpr ((List.take_sublist t ord₁).subset (List.mem_toFinset.mp hv))
  have hD_sum : ∑ v ∈ D, sub₁ v = lbInc sub₁ ord₁ t := by
    unfold lbInc
    rw [List.sum_toFinset _ hD_nd]
  have hD_le_k : ∀ v ∈ D, (nonAdjIn G S v).card ≤ k := by
    intro v hvD
    by_contra hgt
    have hv_gt : k < sub₁ v := hsub₁.gt_of_nonAdj_gt v (hD_sub hvD) (by omega)
    have hv_le : sub₁ v ≤ ∑ w ∈ D, sub₁ w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvD
    omega
  let D_i : ℕ → Finset V := fun i => D ∩ nonAdjPartition G S C i
  have hDi_disj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint D_i := by
    intro i hi j hj hne
    exact (pairwiseDisjoint_nonAdjPartition G S C (Finset.range (k + 1)) hi hj hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hDi_union : (Finset.range (k + 1)).biUnion D_i = D := by
    ext v
    simp only [D_i, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, mem_nonAdjPartition]
    constructor
    · rintro ⟨_, _, hvD, _, _⟩
      exact hvD
    · intro hvD
      exact ⟨(nonAdjIn G S v).card, Nat.lt_succ_of_le (hD_le_k v hvD), hvD, hD_sub hvD, rfl⟩
  have hDi_lb : ∀ i ∈ Finset.range (k + 1),
      i * (D_i i).card + clubMissingLowerBound (r₂ i) (D_i i).card ≤ ∑ v ∈ D_i i, sub₁ v := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hCi : (nonAdjPartition G S C i).Nonempty
    · have hr₁ : 0 < r₁ i := hsub₁.pos_of_nonempty i hik hCi
      have hr_le : r₁ i ≤ r₂ i := hle i hik hCi
      have hanti := clubMissingLowerBound_anti_left (t := (D_i i).card) hr₁ hr_le
      let ord_i := ord₁.filter fun v => decide (v ∈ nonAdjPartition G S C i)
      have hnd_i : ord_i.Nodup := hord₁.nodup.filter _
      have htoF_i : ord_i.toFinset = nonAdjPartition G S C i := by
        ext v
        simp only [ord_i, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨And.right, fun hv =>
          ⟨List.mem_toFinset.mp (hord₁.toFinset_eq.symm ▸ nonAdjPartition_subset G S C i hv), hv⟩⟩
      have hpw_i : (ord_i.map sub₁).Pairwise (· ≤ ·) :=
        hord₁.pairwise_le.sublist (List.filter_sublist.map sub₁)
      have hord_i : IsSubOrdered (nonAdjPartition G S C i) sub₁ ord_i := ⟨hnd_i, htoF_i, hpw_i⟩
      have hlb_i : lbInc sub₁ ord_i (D_i i).card ≤ ∑ v ∈ D_i i, sub₁ v :=
        lbInc_le_sum_of_subset hord_i Finset.inter_subset_right
      have hlb_eq : lbInc sub₁ ord_i (D_i i).card =
          i * (D_i i).card + clubMissingLowerBound (r₁ i) (D_i i).card := by
        let refL : List ℕ :=
          (List.range (nonAdjPartition G S C i).card).map fun m => i + m / r₁ i
        have hpw_ref : refL.Pairwise (· ≤ ·) := by
          rw [List.pairwise_map]
          exact List.pairwise_lt_range.imp fun {a b} hab =>
            Nat.add_le_add_left (Nat.div_le_div_right (le_of_lt hab)) i
        have hmap_eq : ord_i.map sub₁ = refL := by
          apply eq_of_sorted_of_count_eq hpw_i hpw_ref
          intro l
          rw [count_map_eq_card_filter hnd_i, htoF_i, hsub₁.card_filter_eq i hik l]
          rw [count_map_eq_card_filter List.nodup_range]
          congr 1; ext m; simp
        unfold lbInc
        rw [List.map_take, hmap_eq]
        have hle_ci : (D_i i).card ≤ (nonAdjPartition G S C i).card :=
          Finset.card_le_card Finset.inter_subset_right
        have htake_ref : refL.take (D_i i).card =
            (List.range (D_i i).card).map fun m => i + m / r₁ i := by
          simp only [refL, ← List.map_take, List.take_range, Nat.min_eq_left hle_ci]
        rw [htake_ref, clubMissingLowerBound_eq_sum_div hr₁]
        have hsum_range : ((List.range (D_i i).card).map fun m => i + m / r₁ i).sum =
            ∑ m ∈ Finset.range (D_i i).card, (i + m / r₁ i) := by
          rw [← List.sum_toFinset _ List.nodup_range]
          congr 1; ext m; simp
        rw [hsum_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_comm (D_i i).card i]
      omega
    · have hCi_e : nonAdjPartition G S C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCi
      have hDi_e : D_i i = ∅ := by simp [D_i, hCi_e]
      simp [hDi_e]
  have hchoose : ∀ i ∈ Finset.range (k + 1),
      ∃ B ⊆ nonAdjPartition G S C i, B.card = (D_i i).card ∧
        ∑ v ∈ B, sub₂ v = i * (D_i i).card + clubMissingLowerBound (r₂ i) (D_i i).card := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact exists_subset_sum_sub_eq G hsub₂ hord₂ hik
      (Finset.card_le_card Finset.inter_subset_right)
  classical
  let B_i : ℕ → Finset V := fun i =>
    if hi : i ∈ Finset.range (k + 1) then (hchoose i hi).choose else ∅
  have hBi_sub : ∀ i ∈ Finset.range (k + 1), B_i i ⊆ nonAdjPartition G S C i := by
    intro i hi; simp only [B_i, hi, ↓reduceDIte]; exact (hchoose i hi).choose_spec.1
  have hBi_card : ∀ i ∈ Finset.range (k + 1), (B_i i).card = (D_i i).card := by
    intro i hi; simp only [B_i, hi, ↓reduceDIte]; exact (hchoose i hi).choose_spec.2.1
  have hBi_sum : ∀ i ∈ Finset.range (k + 1),
      ∑ v ∈ B_i i, sub₂ v = i * (D_i i).card + clubMissingLowerBound (r₂ i) (D_i i).card := by
    intro i hi; simp only [B_i, hi, ↓reduceDIte]; exact (hchoose i hi).choose_spec.2.2
  have hBi_disj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint B_i := by
    intro i hi j hj hne
    exact (pairwiseDisjoint_nonAdjPartition G S C (Finset.range (k + 1)) hi hj hne).mono
      (hBi_sub i hi) (hBi_sub j hj)
  let B := (Finset.range (k + 1)).biUnion B_i
  have hBsubC : B ⊆ C :=
    Finset.biUnion_subset.mpr fun i hi => (hBi_sub i hi).trans (nonAdjPartition_subset G S C i)
  have hBcard : B.card = t := by
    rw [Finset.card_biUnion (fun i hi j hj hne => hBi_disj hi hj hne),
      Finset.sum_congr rfl hBi_card,
      ← Finset.card_biUnion (fun i hi j hj hne => hDi_disj hi hj hne),
      hDi_union, hD_card]
  have hBsum : ∑ v ∈ B, sub₂ v ≤ k - missingEdgeCount G S := by
    calc ∑ v ∈ B, sub₂ v
        = ∑ i ∈ Finset.range (k + 1), ∑ v ∈ B_i i, sub₂ v :=
          Finset.sum_biUnion (fun i hi j hj hne => hBi_disj hi hj hne)
      _ = ∑ i ∈ Finset.range (k + 1),
            (i * (D_i i).card + clubMissingLowerBound (r₂ i) (D_i i).card) :=
          Finset.sum_congr rfl hBi_sum
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ v ∈ D_i i, sub₁ v := Finset.sum_le_sum hDi_lb
      _ = ∑ v ∈ D, sub₁ v := by
          rw [← hDi_union, Finset.sum_biUnion (fun i hi j hj hne => hDi_disj hi hj hne)]
      _ = lbInc sub₁ ord₁ t := hD_sum
      _ ≤ k - missingEdgeCount G S := hlb₁
  have hlb₂ : lbInc sub₂ ord₂ t ≤ k - missingEdgeCount G S := by
    rw [← hBcard]
    exact (lbInc_le_sum_of_subset hord₂ hBsubC).trans hBsum
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hlb₂⟩)

/-- **CLUB dominates KDBB's vertex upper bound** (`main.tex:255, 365`): for any coloring
re-partition of $C$ disjoint from $S \cup \{v\}$, $CLUB_{G,k}(S \cup \{v\}) \le UB_{G,k}(S, v)$. -/
theorem clubFromOrd_le_kdbbUBVertex {k : ℕ} {S C : Finset V} {v : V} {r : ℕ → ℕ}
    {sub : V → ℕ} {ordC : List V}
    (hdisj : Disjoint (insert v S) C)
    (hsub : IsClubSub G k (insert v S) C r sub)
    (hord : IsSubOrdered C sub ordC) :
    clubFromOrd G k (insert v S) sub ordC ≤ kdbbUBVertex G k S C v := by
  let S' := insert v S
  rw [clubFromOrd_eq, kdbbUBVertex_eq, Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [Finset.sup_le_iff]
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨ht_rng, hlb⟩
  have ht_le : t ≤ ordC.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
  let D := (ordC.take t).toFinset
  have hD_nd : (ordC.take t).Nodup := hord.nodup.sublist (List.take_sublist t ordC)
  have hD_card : D.card = t := by
    rw [List.toFinset_card_of_nodup hD_nd, List.length_take, Nat.min_eq_left ht_le]
  have hD_sub : D ⊆ C := by
    intro w hw
    rw [← hord.toFinset_eq]
    exact List.mem_toFinset.mpr ((List.take_sublist t ordC).subset (List.mem_toFinset.mp hw))
  have hD_sum : ∑ w ∈ D, sub w = lbInc sub ordC t := by
    unfold lbInc
    rw [List.sum_toFinset _ hD_nd]
  let D₁ := D.filter fun w => G.Adj v w
  let D₂ := D.filter fun w => ¬G.Adj v w
  have hDsplit : D.card = D₁.card + D₂.card :=
    (Finset.card_filter_add_card_filter_not (s := D) (p := fun w => G.Adj v w)).symm
  have hD₁le : D₁.card ≤ (C.filter fun w => G.Adj v w).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hD_sub)
  have hvC : v ∉ C := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v S) h
  have hD₂sub : D₂ ⊆ nonAdjIn G (C.erase v) v := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwD, hnadj⟩
    rw [mem_nonAdjIn]
    exact ⟨Finset.mem_erase.mpr ⟨fun h => hvC (h ▸ hD_sub hwD), hD_sub hwD⟩, hnadj⟩
  have hD₂le_cand : D₂.card ≤ (nonAdjIn G (C.erase v) v).card := Finset.card_le_card hD₂sub
  have hD₂le_rem : D₂.card ≤ k - missingEdgeCount G S' := by
    calc D₂.card = ∑ _w ∈ D₂, 1 := by simp
      _ ≤ ∑ w ∈ D₂, sub w := by
        apply Finset.sum_le_sum
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwD, hnadj⟩
        have hpos : 0 < (nonAdjIn G S' w).card :=
          Finset.card_pos.mpr ⟨v, (mem_nonAdjIn G).mpr
            ⟨Finset.mem_insert_self v S, fun h => hnadj h.symm⟩⟩
        exact one_le_sub_of_nonAdj_pos G hsub (hD_sub hwD) hpos
      _ ≤ ∑ w ∈ D, sub w := Finset.sum_le_sum_of_subset (Finset.filter_subset _ D)
      _ = lbInc sub ordC t := hD_sum
      _ ≤ k - missingEdgeCount G S' := hlb
  have hD₂le_min : D₂.card ≤
      min (k - missingEdgeCount G (insert v S)) (nonAdjIn G (C.erase v) v).card :=
    le_min hD₂le_rem hD₂le_cand
  change t ≤ _
  omega

/-- **CLUB dominates KDBB's edge upper bound** (`main.tex:255, 365`): for any coloring
re-partition of $C$ disjoint from $S \cup \{u, v\}$,
$CLUB_{G,k}(S \cup \{u, v\}) \le UB_{G,k}(S, u, v)$. -/
theorem clubFromOrd_le_kdbbUBEdge {k : ℕ} {S C : Finset V} {u v : V} {r : ℕ → ℕ}
    {sub : V → ℕ} {ordC : List V}
    (hdisj : Disjoint (insert u (insert v S)) C)
    (hsub : IsClubSub G k (insert u (insert v S)) C r sub)
    (hord : IsSubOrdered C sub ordC) :
    clubFromOrd G k (insert u (insert v S)) sub ordC ≤ kdbbUBEdge G k S C u v := by
  let S' := insert u (insert v S)
  rw [clubFromOrd_eq, kdbbUBEdge_eq, Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [Finset.sup_le_iff]
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨ht_rng, hlb⟩
  have ht_le : t ≤ ordC.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
  let D := (ordC.take t).toFinset
  have hD_nd : (ordC.take t).Nodup := hord.nodup.sublist (List.take_sublist t ordC)
  have hD_card : D.card = t := by
    rw [List.toFinset_card_of_nodup hD_nd, List.length_take, Nat.min_eq_left ht_le]
  have hD_sub : D ⊆ C := by
    intro w hw
    rw [← hord.toFinset_eq]
    exact List.mem_toFinset.mpr ((List.take_sublist t ordC).subset (List.mem_toFinset.mp hw))
  have hD_sum : ∑ w ∈ D, sub w = lbInc sub ordC t := by
    unfold lbInc
    rw [List.sum_toFinset _ hD_nd]
  let D₁ := D.filter fun w => G.Adj u w ∧ G.Adj v w
  let D₂ := D.filter fun w => ¬(G.Adj u w ∧ G.Adj v w)
  have hDsplit : D.card = D₁.card + D₂.card :=
    (Finset.card_filter_add_card_filter_not (s := D)
      (p := fun w => G.Adj u w ∧ G.Adj v w)).symm
  have hD₁le : D₁.card ≤ (C.filter fun w => G.Adj u w ∧ G.Adj v w).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hD_sub)
  have huC : u ∉ C := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u _) h
  have hvC : v ∉ C := fun h => Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_of_mem (Finset.mem_insert_self v S)) h
  have hD₂sub : D₂ ⊆ ((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwD, hnadj⟩
    refine Finset.mem_filter.mpr ⟨?_, hnadj⟩
    exact Finset.mem_erase.mpr ⟨fun h => hvC (h ▸ hD_sub hwD),
      Finset.mem_erase.mpr ⟨fun h => huC (h ▸ hD_sub hwD), hD_sub hwD⟩⟩
  have hD₂le_cand : D₂.card ≤
      (((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w)).card :=
    Finset.card_le_card hD₂sub
  have hD₂le_rem : D₂.card ≤ k - missingEdgeCount G S' := by
    calc D₂.card = ∑ _w ∈ D₂, 1 := by simp
      _ ≤ ∑ w ∈ D₂, sub w := by
        apply Finset.sum_le_sum
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwD, hnadj⟩
        have hpos : 0 < (nonAdjIn G S' w).card := by
          by_cases huw : G.Adj u w
          · have hvw : ¬G.Adj v w := fun h => hnadj ⟨huw, h⟩
            exact Finset.card_pos.mpr ⟨v, (mem_nonAdjIn G).mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v S), fun h => hvw h.symm⟩⟩
          · exact Finset.card_pos.mpr ⟨u, (mem_nonAdjIn G).mpr
              ⟨Finset.mem_insert_self u _, fun h => huw h.symm⟩⟩
        exact one_le_sub_of_nonAdj_pos G hsub (hD_sub hwD) hpos
      _ ≤ ∑ w ∈ D, sub w := Finset.sum_le_sum_of_subset (Finset.filter_subset _ D)
      _ = lbInc sub ordC t := hD_sum
      _ ≤ k - missingEdgeCount G S' := hlb
  have hD₂le_min : D₂.card ≤
      min (k - missingEdgeCount G (insert u (insert v S)))
        (((C.erase u).erase v).filter fun w => ¬(G.Adj u w ∧ G.Adj v w)).card :=
    le_min hD₂le_rem hD₂le_cand
  change t ≤ _
  omega

/-- **Rule 3 soundness** (`main.tex:604`): if $CLUB_{G,k}(\{v\}) \le LB$ on `U`, then removing
vertex `v` from `U` preserves $\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem rule3_preserves_max {k : ℕ} {U : Finset V} {v : V} {LB : ℕ} {r : ℕ → ℕ}
    {sub : V → ℕ} {ordC : List V}
    (hcol : ∀ i ≤ k, (G.induce (nonAdjPartition G {v} (U.erase v) i : Set V)).Colorable (r i))
    (hsub : IsClubSub G k {v} (U.erase v) r sub)
    (hord : IsSubOrdered (U.erase v) sub ordC)
    (hrule : clubFromOrd G k {v} sub ordC ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn G k (U.erase v) ∅) =
      max LB (maxDefectiveCliqueSizeOn G k U ∅) := by
  apply max_omega_erase_vertex_eq G
  have hsd : U \ {v} = U.erase v := by
    ext w
    simp [and_comm]
  have hclub : maxDefectiveCliqueSizeOn G k U {v} ≤ clubFromOrd G k {v} sub ordC :=
    maxDefectiveCliqueSizeOn_le_clubFromOrd G (U := U) (S := {v})
      (hsd.symm ▸ hcol) (hsd.symm ▸ hsub) (hsd.symm ▸ hord)
  exact hclub.trans hrule

/-- **Rule 4 soundness** (`main.tex:606`): if $CLUB_{G,k}(\{u, v\}) \le LB$ on `U`, then removing
edge `{u, v}` preserves $\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem rule4_preserves_max {k : ℕ} {U : Finset V} {u v : V} {LB : ℕ} {r : ℕ → ℕ}
    {sub : V → ℕ} {ordC : List V}
    (hcol : ∀ i ≤ k,
      (G.induce (nonAdjPartition G {u, v} ((U.erase u).erase v) i : Set V)).Colorable (r i))
    (hsub : IsClubSub G k {u, v} ((U.erase u).erase v) r sub)
    (hord : IsSubOrdered ((U.erase u).erase v) sub ordC)
    (hrule : clubFromOrd G k {u, v} sub ordC ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn (G.deleteEdges {s(u, v)}) k U ∅) =
      max LB (maxDefectiveCliqueSizeOn G k U ∅) := by
  apply max_omega_deleteEdge_eq G
  have hsd : U \ {u, v} = (U.erase u).erase v := by
    ext w
    simp [Finset.mem_sdiff, Finset.mem_erase]
    tauto
  have hclub : maxDefectiveCliqueSizeOn G k U {u, v} ≤ clubFromOrd G k {u, v} sub ordC :=
    maxDefectiveCliqueSizeOn_le_clubFromOrd G (U := U) (S := {u, v})
      (hsd.symm ▸ hcol) (hsd.symm ▸ hsub) (hsd.symm ▸ hord)
  exact hclub.trans hrule

end ClubDefinition

end Papers.arxiv_2308_07235

end
