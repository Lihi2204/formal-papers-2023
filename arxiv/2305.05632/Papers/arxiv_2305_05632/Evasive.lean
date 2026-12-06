module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_05632.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Subspace-Evasive Point Sets in Finite Affine Spaces

This module establishes existence and size bounds for $(k, c)$-subspace evasive point sets in
finite affine spaces $\mathrm{AG}(n, q)$:

* Improved probabilistic alteration lower bounds for $(k, c)$-subspace evasive sets over
  $\mathbb{F}_2$ and over general finite fields $\mathbb{F}_q$ ($k + 1 \le c < q^k$), together
  with an explicit factorial-free lower bound over $\mathbb{F}_2$, a counterexample to the
  unguarded Stirling bound at $c \ge 2^k$, and the trivial full-space regime $c \ge |F|^k$.
* Sharpness of the threshold $c \le k$, where every $(k, c)$-subspace evasive subset of $F^n$
  ($k \le n$) has cardinality at most $c$.
* Uniform positive-constant lower bounds over arbitrary finite fields, Guruswami's evasive-set
  bound, and the resulting non-forcing corollary in $\mathrm{AG}(n, 2)$.
* The Sudakov–Tomon upper bound showing that for $k \ge 1$, if $n$ is sufficiently large with
  respect to $k$, then every dense subset $S \subseteq F^n$ of size at least
  $|F|^{n(1 - \varepsilon)}$ ($\varepsilon \in (0, 0.05)$) fails to be
  $(k, (k - \log_2(1/\varepsilon)) / (8\varepsilon))$-subspace evasive, together with the
  accompanying remark on the full-flat boundary $c = |F|^k - 1$ and the threshold inequality
  $(k - \log_2(1/\varepsilon)) / (8\varepsilon) < 2^{k - 3}$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Explicit Constants for the Alteration Lower Bound -/

/-- Explicit leading constant $K(k, c)$ in the alteration lower bound for $(k, c)$-subspace evasive
subsets of $\mathbb{F}_2^n$. -/
noncomputable def evasiveConstF2 (k c : ℕ) : ℝ :=
  ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
    (2 * Real.exp (2 / 3) * ((c : ℝ) + 1) * ((2 ^ k).choose (c + 1) : ℝ)) ^
      (-(1 : ℝ) / (c : ℝ))

/-- Unapplied definitional equality for `evasiveConstF2`. -/
theorem evasiveConstF2_def :
    evasiveConstF2 = fun (k c : ℕ) ↦
      ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
        (2 * Real.exp (2 / 3) * ((c : ℝ) + 1) * ((2 ^ k).choose (c + 1) : ℝ)) ^
          (-(1 : ℝ) / (c : ℝ)) := by
  rfl

/-- Pointwise evaluation of `evasiveConstF2`. -/
@[simp]
theorem evasiveConstF2_apply (k c : ℕ) :
    evasiveConstF2 k c =
      ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
        (2 * Real.exp (2 / 3) * ((c : ℝ) + 1) * ((2 ^ k).choose (c + 1) : ℝ)) ^
          (-(1 : ℝ) / (c : ℝ)) := by
  rfl

/-- Positivity of `evasiveConstF2 k c` in the non-trivial regime $1 \le c < 2^k$. -/
theorem evasiveConstF2_pos {k c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < 2 ^ k) :
    0 < evasiveConstF2 k c := by
  rw [evasiveConstF2_apply]
  have hchoose : 0 < ((2 ^ k).choose (c + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : c + 1 ≤ 2 ^ k)
  positivity

/-- Explicit leading constant $K(q, k, c)$ in the alteration lower bound for $(k, c)$-subspace
evasive subsets of $\mathbb{F}_q^n$ ($q > 2$). -/
noncomputable def evasiveConstFq (q k c : ℕ) : ℝ :=
  ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
    (2 * Real.exp (1 / ((q : ℝ) - 2)) * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)) ^
      (-(1 : ℝ) / (c : ℝ))

/-- Unapplied definitional equality for `evasiveConstFq`. -/
theorem evasiveConstFq_def :
    evasiveConstFq = fun (q k c : ℕ) ↦
      ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
        (2 * Real.exp (1 / ((q : ℝ) - 2)) * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)) ^
          (-(1 : ℝ) / (c : ℝ)) := by
  rfl

/-- Pointwise evaluation of `evasiveConstFq`. -/
@[simp]
theorem evasiveConstFq_apply (q k c : ℕ) :
    evasiveConstFq q k c =
      ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
        (2 * Real.exp (1 / ((q : ℝ) - 2)) * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)) ^
          (-(1 : ℝ) / (c : ℝ)) := by
  rfl

/-- Positivity of `evasiveConstFq q k c` in the non-trivial regime $q > 2$ and $1 \le c < q^k$. -/
theorem evasiveConstFq_pos {q k c : ℕ} (hq : 2 < q) (hc1 : 1 ≤ c) (hc2 : c < q ^ k) :
    0 < evasiveConstFq q k c := by
  rw [evasiveConstFq_apply]
  have hq_sub : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (2 : ℝ) < q := by exact_mod_cast hq
    linarith
  have hchoose : 0 < ((q ^ k).choose (c + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : c + 1 ≤ q ^ k)
  positivity

private theorem isSubspaceEvasive_of_card_le {F : Type*} [Field F] {n k : ℕ} {c : ℝ}
    {S : Finset (Fin n → F)} (h : (S.card : ℝ) ≤ c) :
    IsSubspaceEvasive F k c S :=
  isSubspaceEvasive_iff.mpr fun H _ ↦
    (Nat.cast_le.mpr (Finset.card_le_card (flatInter_subset S H))).trans h

/-- In the trivial regime $c \ge |F|^k$, the full space $F^n$ is $(k, c)$-subspace evasive (of
cardinality $|F|^n$), since every $k$-flat has cardinality $|F|^k$. -/
theorem isSubspaceEvasive_univ {F : Type*} [Field F] [Fintype F] {n k c : ℕ}
    (hc : Fintype.card F ^ k ≤ c) :
    IsSubspaceEvasive F k c (Finset.univ : Finset (Fin n → F)) :=
  isSubspaceEvasive_iff.mpr fun _ hH ↦ by
    exact_mod_cast (card_flatInter_le_pow Finset.univ hH).trans hc

/-! ### Finite Double-Counting and Alteration Engine -/

/-- Falling-factorial binomial ratio bound: for $r \le m \le N$ and $N \ge 1$,
$\binom{N - r}{m - r} \le \binom{N}{m} (m / N)^r$. -/
private theorem choose_sub_le_choose_mul_div_pow :
    ∀ r : ℕ, ∀ {m N : ℕ}, 1 ≤ N → r ≤ m → m ≤ N →
      (((N - r).choose (m - r) : ℕ) : ℝ) ≤ (N.choose m : ℝ) * ((m : ℝ) / (N : ℝ)) ^ r
  | 0, m, N, _, _, _ => by simp
  | r + 1, m, N, hN, hrm, hmN => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by omega⟩
    have hm'n' : m' ≤ n' := by omega
    have hr_le : r ≤ m' := by omega
    rcases eq_or_lt_of_le (Nat.zero_le n') with rfl | hn'
    · have hm'0 : m' = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hm'0; subst hr0; simp
    · have hih := choose_sub_le_choose_mul_div_pow r hn' hr_le hm'n'
      have hsubN : n' + 1 - (r + 1) = n' - r := by omega
      have hsubM : m' + 1 - (r + 1) = m' - r := by omega
      rw [hsubN, hsubM]
      have hfrac : (m' : ℝ) / (n' : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have : (m' : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hm'n'
        linarith
      have hpow : ((m' : ℝ) / (n' : ℝ)) ^ r ≤ (((m' + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) ^ r :=
        pow_le_pow_left₀ (by positivity) hfrac r
      have habsorb : (n'.choose m' : ℝ) =
          ((n' + 1).choose (m' + 1) : ℝ) * (((m' + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) := by
        have hnat : (n' + 1) * n'.choose m' = (n' + 1).choose (m' + 1) * (m' + 1) :=
          Nat.add_one_mul_choose_eq n' m'
        have hreal : ((n' + 1 : ℕ) : ℝ) * (n'.choose m' : ℝ) =
            ((n' + 1).choose (m' + 1) : ℝ) * ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [mul_div_assoc', eq_div_iff (by positivity : ((n' + 1 : ℕ) : ℝ) ≠ 0)]
        linarith
      calc (((n' - r).choose (m' - r) : ℕ) : ℝ)
          ≤ (n'.choose m' : ℝ) * ((m' : ℝ) / (n' : ℝ)) ^ r := hih
        _ ≤ (n'.choose m' : ℝ) * (((m' + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((n' + 1).choose (m' + 1) : ℝ) *
              (((m' + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) ^ (r + 1) := by
            rw [habsorb, pow_succ']; ring

/-- Number of $m$-element subsets of $F^n$ containing a given $r$-element subset $A$ ($r \le m \le
|F|^n$). -/
private theorem card_powersetCard_superset {F : Type*} [Fintype F] [DecidableEq F]
    {n m r : ℕ} {A : Finset (Fin n → F)} (hA : A.card = r) (hrm : r ≤ m) :
    (((Finset.univ : Finset (Fin n → F)).powersetCard m).filter (fun T ↦ A ⊆ T)).card =
      (Fintype.card F ^ n - r).choose (m - r) := by
  have huniv : (Finset.univ : Finset (Fin n → F)).card = Fintype.card F ^ n := by simp
  have hbij : (((Finset.univ : Finset (Fin n → F)).powersetCard m).filter (fun T ↦ A ⊆ T)).card =
      (((Finset.univ : Finset (Fin n → F)) \ A).powersetCard (m - r)).card := by
    refine Finset.card_bij (fun T _ ↦ T \ A) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ h ↦ ?_)
        (fun U hU ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) (Finset.Subset.refl A), ?_⟩
      rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hA]
    · rw [Finset.mem_filter] at hT₁ hT₂
      calc T₁ = T₁ \ A ∪ A := (Finset.sdiff_union_of_subset hT₁.2).symm
        _ = T₂ \ A ∪ A := by rw [h]
        _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
    · rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint U A :=
        Disjoint.mono_left hU.1 disjoint_sdiff_self_left
      refine ⟨U ∪ A, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hU.2, hA]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    huniv, hA]

/-- Exact double-counting identity for $(c + 1)$-point intersections of $m$-subsets with $k$-flats
in $\mathrm{AG}(n, F)$. -/
private theorem sum_choose_flatInter_eq {F : Type*} [Field F] [Fintype F]
    (n k m r : ℕ) (hrm : r ≤ m)
    [DecidablePred fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H] :
    ∑ T ∈ (Finset.univ : Finset (Fin n → F)).powersetCard m,
        ∑ H ∈ Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H),
          ((flatInter T H).card).choose r =
      (Fintype.card F ^ (n - k) * qBinom (Fintype.card F) n k) *
        (Fintype.card F ^ k).choose r *
        (Fintype.card F ^ n - r).choose (m - r) := by
  let Ω := (Finset.univ : Finset (Fin n → F)).powersetCard m
  let Flats₀ := Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H)
  change ∑ T ∈ Ω, ∑ H ∈ Flats₀, ((flatInter T H).card).choose r = _
  classical
  let Flats := Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H)
  have hFlats₀ : Flats₀ = Flats := by ext H; simp [Flats₀, Flats]
  rw [hFlats₀, Finset.sum_comm]
  have hinner : ∀ H ∈ Flats,
      ∑ T ∈ Ω, ((flatInter T H).card).choose r =
        (Fintype.card F ^ k).choose r * (Fintype.card F ^ n - r).choose (m - r) := by
    intro H hH
    have hK : IsKFlat F k H := (Finset.mem_filter.mp hH).2
    let UH := flatInter (Finset.univ : Finset (Fin n → F)) H
    have hUH_card : UH.card = Fintype.card F ^ k := card_flatInter_univ_of_isKFlat hK
    have hpow_eq : ∀ T ∈ Ω,
        (flatInter T H).powersetCard r = (UH.powersetCard r).filter (fun A ↦ A ⊆ T) := by
      intro T _
      ext A
      simp only [UH, Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨hsub.trans (flatInter_mono (Finset.subset_univ T) H), hcard⟩,
          hsub.trans (flatInter_subset T H)⟩
      · rintro ⟨⟨hsubU, hcard⟩, hsubT⟩
        refine ⟨fun x hx ↦ mem_flatInter.mpr ⟨hsubT hx, (mem_flatInter.mp (hsubU hx)).2⟩, hcard⟩
    calc ∑ T ∈ Ω, ((flatInter T H).card).choose r
        = ∑ T ∈ Ω, ((flatInter T H).powersetCard r).card := by
            refine Finset.sum_congr rfl fun T _ ↦ (Finset.card_powersetCard r _).symm
      _ = ∑ T ∈ Ω, ((UH.powersetCard r).filter (fun A ↦ A ⊆ T)).card := by
            refine Finset.sum_congr rfl fun T hT ↦ by rw [hpow_eq T hT]
      _ = ∑ A ∈ UH.powersetCard r, (Ω.filter (fun T ↦ A ⊆ T)).card := by
            simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
      _ = ∑ _A ∈ UH.powersetCard r, (Fintype.card F ^ n - r).choose (m - r) := by
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            exact card_powersetCard_superset (Finset.mem_powersetCard.mp hA).2 hrm
      _ = (Fintype.card F ^ k).choose r * (Fintype.card F ^ n - r).choose (m - r) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hUH_card]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hFlats : Flats.card = Fintype.card F ^ (n - k) * qBinom (Fintype.card F) n k :=
    card_kFlats_eq F n k
  rw [hFlats]; ring

/-- Unified probabilistic alteration lemma over any finite field $F$: given an upper bound
$\binom{n}{k}_{|F|} < |F|^{(n - k) k} \alpha$ with $\alpha \ge 1$ and $k + 1 \le c < |F|^k$,
there exists a $(k, c)$-subspace evasive set $S \subseteq F^n$ of size strictly exceeding
$K_\alpha |F|^{n (1 - k / c)} - 1$. -/
private theorem exists_evasive_alteration {F : Type*} [Field F] [Fintype F]
    {n k c : ℕ} {α : ℝ} (hk : 1 ≤ k) (hc1 : k + 1 ≤ c) (hc2 : c < Fintype.card F ^ k)
    (hn : k < n) (hα : 1 ≤ α)
    (hqb : ((qBinom (Fintype.card F) n k : ℕ) : ℝ) <
      (Fintype.card F : ℝ) ^ ((n - k) * k) * α) :
    ∃ S : Finset (Fin n → F),
      IsSubspaceEvasive F k c S ∧
        ((c : ℝ) / ((c : ℝ) + 1)) *
          (Fintype.card F : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
          (α * ((c : ℝ) + 1) * ((Fintype.card F ^ k).choose (c + 1) : ℝ)) ^
            (-(1 : ℝ) / (c : ℝ)) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) - 1 < (S.card : ℝ) := by
  classical
  let q : ℕ := Fintype.card F
  have hq_eq : q = Fintype.card F := rfl
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hcqk : c < q ^ k := by rwa [hq_eq]
  have hchoose_pos : 1 ≤ (q ^ k).choose (c + 1) := Nat.choose_pos (by omega)
  have hchoose_rpos : (0 : ℝ) < ((q ^ k).choose (c + 1) : ℝ) := by exact_mod_cast hchoose_pos
  let D : ℝ := α * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)
  have hD_gt1 : 1 < D := by
    have hc1_gt : (1 : ℝ) < (c : ℝ) + 1 := by linarith
    have hch1 : (1 : ℝ) ≤ ((q ^ k).choose (c + 1) : ℝ) := by exact_mod_cast hchoose_pos
    have hαc : 1 < α * ((c : ℝ) + 1) := by nlinarith
    dsimp [D]
    nlinarith
  have hD_pos : 0 < D := by linarith
  let K : ℝ := ((c : ℝ) / ((c : ℝ) + 1)) * (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
    D ^ (-(1 : ℝ) / (c : ℝ))
  let mOpt : ℝ := (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
    (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) * D ^ (-(1 : ℝ) / (c : ℝ))
  have hmOpt_pos : 0 < mOpt := by dsimp [mOpt]; positivity
  have hKmOpt : ((c : ℝ) / ((c : ℝ) + 1)) * mOpt =
      K * (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by dsimp [K, mOpt]; ring
  by_cases hsmall : mOpt < (c : ℝ) + 1
  · have hcle : c ≤ (Finset.univ : Finset (Fin n → F)).card := by
      have hk_le_n : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn.le
      have huniv : (Finset.univ : Finset (Fin n → F)).card = q ^ n := by simp [q]
      exact hcqk.le.trans (hk_le_n.trans_eq huniv.symm)
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hcle
    refine ⟨S, isSubspaceEvasive_of_card_le (by rw [hScard]), ?_⟩
    rw [hScard, ← hKmOpt]
    have hlt : ((c : ℝ) / ((c : ℝ) + 1)) * mOpt < c := by
      calc ((c : ℝ) / ((c : ℝ) + 1)) * mOpt
          < ((c : ℝ) / ((c : ℝ) + 1)) * ((c : ℝ) + 1) :=
            mul_lt_mul_of_pos_left hsmall (by positivity)
        _ = c := div_mul_cancel₀ _ (by positivity)
    linarith
  · push Not at hsmall
    have hmOpt_lt_qn : mOpt < (q ^ n : ℝ) := by
      have hDrpow : D ^ (-(1 : ℝ) / (c : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hD_gt1
          (div_neg_of_neg_of_pos (by norm_num) hc_pos)
      have hexp_le : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) + ((k * (k + 1) : ℕ) : ℝ) / (c : ℝ) ≤
          (n : ℝ) := by
        have hnk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        have hident : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) + ((k * (k + 1) : ℕ) : ℝ) / (c : ℝ) =
            (n : ℝ) - ((n : ℝ) - (k : ℝ) - 1) * (k : ℝ) / (c : ℝ) := by
          push_cast; field_simp; ring
        rw [hident]
        have hnonneg : 0 ≤ ((n : ℝ) - (k : ℝ) - 1) * (k : ℝ) / (c : ℝ) :=
          div_nonneg (mul_nonneg (by linarith) (by positivity)) hc_pos.le
        linarith
      have hqpow_le : (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
          (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) ≤ (q ^ n : ℝ) := by
        rw [← Real.rpow_add hq_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le).trans_eq (Real.rpow_natCast q n)
      dsimp [mOpt]
      calc (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
              (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) * D ^ (-(1 : ℝ) / (c : ℝ))
          < (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
              (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) * 1 :=
            mul_lt_mul_of_pos_left hDrpow (by positivity)
        _ ≤ (q ^ n : ℝ) := by rw [mul_one]; exact hqpow_le
    let m : ℕ := Nat.floor mOpt
    have hcm : c + 1 ≤ m := by
      refine Nat.le_floor ?_
      exact_mod_cast hsmall
    have hm_le_opt : (m : ℝ) ≤ mOpt := Nat.floor_le hmOpt_pos.le
    have hopt_lt_m : mOpt - 1 < (m : ℝ) := Nat.sub_one_lt_floor mOpt
    have hm_le_qn : m ≤ q ^ n := by
      have : (m : ℝ) < ((q ^ n : ℕ) : ℝ) := by
        simpa using hm_le_opt.trans_lt hmOpt_lt_qn
      exact (Nat.cast_lt.mp this).le
    let Ω := (Finset.univ : Finset (Fin n → F)).powersetCard m
    let Flats := Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H)
    let badSubsets (T : Finset (Fin n → F)) : Finset (Finset (Fin n → F)) :=
      (T.powersetCard (c + 1)).filter (fun A ↦ ∃ H ∈ Flats, A ⊆ flatInter T H)
    let pickPt (A : Finset (Fin n → F)) : Fin n → F :=
      if h : A.Nonempty then h.choose else 0
    let alter (T : Finset (Fin n → F)) : Finset (Fin n → F) :=
      T \ (badSubsets T).image pickPt
    have halter_evasive : ∀ T : Finset (Fin n → F), IsSubspaceEvasive F k c (alter T) := by
      intro T
      rw [isSubspaceEvasive_iff]
      intro H hH
      by_contra hnot
      push Not at hnot
      have hcard_ge : c + 1 ≤ (flatInter (alter T) H).card := by
        have hlt : c < (flatInter (alter T) H).card := by exact_mod_cast hnot
        omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard_ge
      have halter_sub : alter T ⊆ T := Finset.sdiff_subset
      have hAT : A ⊆ flatInter T H := hAsub.trans (flatInter_mono halter_sub H)
      have hAbad : A ∈ badSubsets T := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨hAT.trans (flatInter_subset T H), hAcard⟩, H, Finset.mem_filter.mpr
          ⟨Finset.mem_univ H, hH⟩, hAT⟩
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hpickA : pickPt A ∈ A := by
        dsimp [pickPt]
        split_ifs
        exact hAne.choose_spec
      have hmem_alter : pickPt A ∈ alter T :=
        (mem_flatInter.mp (hAsub hpickA)).1
      have hmem_img : pickPt A ∈ (badSubsets T).image pickPt :=
        Finset.mem_image_of_mem pickPt hAbad
      exact (Finset.mem_sdiff.mp hmem_alter).2 hmem_img
    have hbad_le : ∀ T : Finset (Fin n → F),
        (badSubsets T).card ≤ ∑ H ∈ Flats, ((flatInter T H).card).choose (c + 1) := by
      intro T
      have hsub : badSubsets T ⊆
          Flats.biUnion (fun H ↦ (flatInter T H).powersetCard (c + 1)) := by
        intro A hA
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
        obtain ⟨⟨_, hAcard⟩, H, hH, hAH⟩ := hA
        exact Finset.mem_biUnion.mpr ⟨H, hH, Finset.mem_powersetCard.mpr ⟨hAH, hAcard⟩⟩
      calc (badSubsets T).card
          ≤ (Flats.biUnion (fun H ↦ (flatInter T H).powersetCard (c + 1))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ H ∈ Flats, ((flatInter T H).powersetCard (c + 1)).card := Finset.card_biUnion_le
        _ = ∑ H ∈ Flats, ((flatInter T H).card).choose (c + 1) :=
            Finset.sum_congr rfl fun H _ ↦ Finset.card_powersetCard _ _
    have halter_card : ∀ T ∈ Ω,
        (m : ℝ) - ((badSubsets T).card : ℝ) ≤ ((alter T).card : ℝ) := by
      intro T hT
      have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
      have himg : ((badSubsets T).image pickPt).card ≤ (badSubsets T).card :=
        Finset.card_image_le
      have hsdiff : T.card - ((badSubsets T).image pickPt).card ≤ (alter T).card :=
        Finset.le_card_sdiff _ _
      have hnat : m ≤ (alter T).card + (badSubsets T).card := by omega
      have hreal : (m : ℝ) ≤ ((alter T).card : ℝ) + ((badSubsets T).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hΩcard_nat : Ω.card = (q ^ n).choose m := by
      simp [Ω, q]
    have hΩpos : 0 < (Ω.card : ℝ) := by
      rw [hΩcard_nat]
      exact_mod_cast Nat.choose_pos hm_le_qn
    have hsum_bad : ∑ T ∈ Ω, ((badSubsets T).card : ℝ) <
        (Ω.card : ℝ) * ((1 / ((c : ℝ) + 1)) * mOpt) := by
      have hsum1 : ∑ T ∈ Ω, ((badSubsets T).card : ℝ) ≤
          ∑ T ∈ Ω, ∑ H ∈ Flats, (((flatInter T H).card).choose (c + 1) : ℝ) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        exact_mod_cast hbad_le T
      have hsum_eq : ∑ T ∈ Ω, ∑ H ∈ Flats, (((flatInter T H).card).choose (c + 1) : ℝ) =
          (((q ^ (n - k) * qBinom q n k) * (q ^ k).choose (c + 1) *
            (q ^ n - (c + 1)).choose (m - (c + 1)) : ℕ) : ℝ) := by
        exact_mod_cast sum_choose_flatInter_eq (F := F) n k m (c + 1) hcm
      have hch_sub_pos : 0 < (((q ^ n - (c + 1)).choose (m - (c + 1)) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hm_le_qn (c + 1))
      have hqb_mul : (((q ^ (n - k) * qBinom q n k : ℕ) : ℝ)) <
          (q : ℝ) ^ ((n - k) * (k + 1)) * α := by
        calc (((q ^ (n - k) * qBinom q n k : ℕ) : ℝ))
            = (q : ℝ) ^ (n - k) * ((qBinom q n k : ℕ) : ℝ) := by push_cast; rfl
          _ < (q : ℝ) ^ (n - k) * ((q : ℝ) ^ ((n - k) * k) * α) :=
              mul_lt_mul_of_pos_left hqb (by positivity)
          _ = (q : ℝ) ^ ((n - k) * (k + 1)) * α := by
              rw [← mul_assoc, ← pow_add, show n - k + (n - k) * k = (n - k) * (k + 1) by ring]
      have hch_ratio := choose_sub_le_choose_mul_div_pow (c + 1)
        (Nat.one_le_pow n q (by omega)) hcm hm_le_qn
      have hm_pow_le : ((m : ℝ) / ((q ^ n : ℕ) : ℝ)) ^ (c + 1) ≤
          (mOpt / ((q ^ n : ℕ) : ℝ)) ^ (c + 1) :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hm_le_opt (by positivity)) (c + 1)
      let eNat : ℕ := n * c - n * k + k * (k + 1)
      have heNat_add : eNat + (n - k) * (k + 1) = n * (c + 1) := by
        dsimp [eNat]
        have hnk : k ≤ n := hn.le
        have hkc : k ≤ c := by omega
        zify [hnk, Nat.mul_le_mul_left n hkc]
        ring
      have hmOpt_eq_rpow : mOpt = ((q : ℝ) ^ eNat / D) ^ (1 / (c : ℝ)) := by
        have hexp : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) + ((k * (k + 1) : ℕ) : ℝ) / (c : ℝ) =
            (eNat : ℝ) * (1 / (c : ℝ)) := by
          dsimp [eNat]
          rw [Nat.cast_add, Nat.cast_sub (Nat.mul_le_mul_left n (by omega : k ≤ c))]
          push_cast; field_simp
        have hqpart : (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
            (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) =
            ((q : ℝ) ^ eNat) ^ (1 / (c : ℝ)) := by
          rw [← Real.rpow_add hq_pos, hexp, Real.rpow_mul hq_pos.le, Real.rpow_natCast]
        have hDpart : D ^ (-(1 : ℝ) / (c : ℝ)) = (D⁻¹) ^ (1 / (c : ℝ)) := by
          rw [Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le, neg_div]
        dsimp [mOpt]
        rw [hqpart, hDpart, ← Real.mul_rpow (by positivity) (by positivity), ← div_eq_mul_inv]
      have hmOpt_pow_c : mOpt ^ c = (q : ℝ) ^ eNat / D := by
        rw [hmOpt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hc_pos.ne', Real.rpow_one]
      have hkey : (q : ℝ) ^ ((n - k) * (k + 1)) * α * ((q ^ k).choose (c + 1) : ℝ) *
          (mOpt / ((q ^ n : ℕ) : ℝ)) ^ (c + 1) = (1 / ((c : ℝ) + 1)) * mOpt := by
        rw [div_pow, pow_succ, hmOpt_pow_c]
        have hqnpow : (((q ^ n : ℕ) : ℝ)) ^ (c + 1) =
            (q : ℝ) ^ eNat * (q : ℝ) ^ ((n - k) * (k + 1)) := by
          rw [Nat.cast_pow, ← pow_mul, ← heNat_add, pow_add]
        rw [hqnpow]
        dsimp [D]
        field_simp
      calc ∑ T ∈ Ω, ((badSubsets T).card : ℝ)
          ≤ (((q ^ (n - k) * qBinom q n k) * (q ^ k).choose (c + 1) *
              (q ^ n - (c + 1)).choose (m - (c + 1)) : ℕ) : ℝ) := hsum1.trans_eq hsum_eq
        _ = (((q ^ (n - k) * qBinom q n k : ℕ) : ℝ)) *
              (((q ^ k).choose (c + 1) : ℝ) *
                (((q ^ n - (c + 1)).choose (m - (c + 1)) : ℕ) : ℝ)) := by
              push_cast; ring
        _ < ((q : ℝ) ^ ((n - k) * (k + 1)) * α) *
              (((q ^ k).choose (c + 1) : ℝ) *
                (((q ^ n - (c + 1)).choose (m - (c + 1)) : ℕ) : ℝ)) :=
              mul_lt_mul_of_pos_right hqb_mul (mul_pos hchoose_rpos hch_sub_pos)
        _ ≤ ((q : ℝ) ^ ((n - k) * (k + 1)) * α) *
              (((q ^ k).choose (c + 1) : ℝ) *
                (((q ^ n).choose m : ℝ) * ((m : ℝ) / ((q ^ n : ℕ) : ℝ)) ^ (c + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hch_ratio hchoose_rpos.le) (by positivity)
        _ = (Ω.card : ℝ) * ((q : ℝ) ^ ((n - k) * (k + 1)) * α *
              ((q ^ k).choose (c + 1) : ℝ) * ((m : ℝ) / ((q ^ n : ℕ) : ℝ)) ^ (c + 1)) := by
              rw [hΩcard_nat]; ring
        _ ≤ (Ω.card : ℝ) * ((q : ℝ) ^ ((n - k) * (k + 1)) * α *
              ((q ^ k).choose (c + 1) : ℝ) * (mOpt / ((q ^ n : ℕ) : ℝ)) ^ (c + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hm_pow_le (by positivity)) hΩpos.le
        _ = (Ω.card : ℝ) * ((1 / ((c : ℝ) + 1)) * mOpt) := by rw [hkey]
    have hsum_alter : (Ω.card : ℝ) *
        (K * (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) - 1) <
        ∑ T ∈ Ω, ((alter T).card : ℝ) := by
      have hsum_ge : ∑ T ∈ Ω, ((m : ℝ) - ((badSubsets T).card : ℝ)) ≤
          ∑ T ∈ Ω, ((alter T).card : ℝ) := Finset.sum_le_sum halter_card
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_ge
      have hstep : (Ω.card : ℝ) * (((c : ℝ) / ((c : ℝ) + 1)) * mOpt - 1) <
          (Ω.card : ℝ) * (m : ℝ) - ∑ T ∈ Ω, ((badSubsets T).card : ℝ) := by
        have h1 : (Ω.card : ℝ) * (mOpt - 1 - (1 / ((c : ℝ) + 1)) * mOpt) <
            (Ω.card : ℝ) * ((m : ℝ) - (1 / ((c : ℝ) + 1)) * mOpt) :=
          mul_lt_mul_of_pos_left (by linarith) hΩpos
        have h2 : mOpt - 1 - (1 / ((c : ℝ) + 1)) * mOpt =
            ((c : ℝ) / ((c : ℝ) + 1)) * mOpt - 1 := by
          field_simp; ring
        rw [h2] at h1
        linarith
      rw [hKmOpt] at hstep
      exact hstep.trans_le hsum_ge
    by_contra hall
    push Not at hall
    have hle_all : ∑ T ∈ Ω, ((alter T).card : ℝ) ≤
        ∑ _T ∈ Ω, (K * (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) - 1) :=
      Finset.sum_le_sum fun T _ ↦ hall (alter T) (halter_evasive T)
    rw [Finset.sum_const, nsmul_eq_mul] at hle_all
    linarith

/-! ### Alteration Bounds over $\mathbb{F}_2$ and $\mathbb{F}_q$, and Threshold Sharpness -/

/-- Strong non-floored alteration bound over $\mathbb{F}_2$ when $k + 1 \le c < 2^k$. -/
private theorem exists_evasive_F2_lt_pow {n k c : ℕ} (hk : 1 ≤ k) (hc1 : k + 1 ≤ c)
    (hc2 : c < 2 ^ k) (hn : k < n) :
    ∃ S : Finset (Fin n → ZMod 2),
      IsSubspaceEvasive (ZMod 2) k c S ∧
        evasiveConstF2 k c * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) - 1 <
          (S.card : ℝ) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hqb : ((qBinom (Fintype.card (ZMod 2)) n k : ℕ) : ℝ) <
      (Fintype.card (ZMod 2) : ℝ) ^ ((n - k) * k) * (2 * Real.exp (2 / 3)) := by
    rw [hcard, Nat.cast_ofNat]
    calc ((qBinom 2 n k : ℕ) : ℝ)
        < (2 : ℝ) ^ ((n - k) * k + 1) * Real.exp (2 / 3) := qBinom_two_lt n k
      _ = (2 : ℝ) ^ ((n - k) * k) * (2 * Real.exp (2 / 3)) := by rw [pow_succ]; ring
  have hα : (1 : ℝ) ≤ 2 * Real.exp (2 / 3) := by
    have : (1 : ℝ) ≤ Real.exp (2 / 3) := Real.one_le_exp (by positivity)
    linarith
  obtain ⟨S, hS, hbound⟩ := exists_evasive_alteration (F := ZMod 2) hk hc1
    (by rwa [hcard]) hn hα hqb
  refine ⟨S, hS, ?_⟩
  rw [hcard, Nat.cast_ofNat] at hbound
  simpa [evasiveConstF2_apply] using hbound

/-- Improved alteration lower bound on $(k, c)$-subspace evasive sets in $\mathrm{AG}(n, 2)$:
for $k \ge 1$, $k + 1 \le c < 2^k$, and $n > k$, there exists a $(k, c)$-subspace evasive set in
$\mathbb{F}_2^n$ of size at least $\lfloor K(k, c) \cdot 2^{n(1 - k / c)} \rfloor - 1$. -/
theorem exists_evasive_F2 {n k c : ℕ} (hk : 1 ≤ k) (hc : k + 1 ≤ c) (hc2 : c < 2 ^ k)
    (hn : k < n) :
    ∃ S : Finset (Fin n → ZMod 2),
      IsSubspaceEvasive (ZMod 2) k c S ∧
        (⌊evasiveConstF2 k c * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))⌋ : ℝ) - 1 ≤
          (S.card : ℝ) := by
  obtain ⟨S, hS, hgt⟩ := exists_evasive_F2_lt_pow hk hc hc2 hn
  refine ⟨S, hS, ?_⟩
  have hfl : (⌊evasiveConstF2 k c * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))⌋ : ℝ) ≤
      evasiveConstF2 k c * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) :=
    Int.floor_le _
  linarith

/-- Explicit factorial-free alteration lower bound for $(k, c)$-subspace evasive sets in
$\mathrm{AG}(n, 2)$ ($k + 1 \le c < 2^k$, $n > k$): there exists a $(k, c)$-subspace evasive set of
size at least $2^{(n - k)(1 - k / c)} \cdot \frac{c^2}{2 e (c + 1)} - 1$. -/
theorem exists_evasive_F2_explicit {n k c : ℕ} (hk : 1 ≤ k) (hc : k + 1 ≤ c)
    (hc2 : c < 2 ^ k) (hn : k < n) :
    ∃ S : Finset (Fin n → ZMod 2),
      IsSubspaceEvasive (ZMod 2) k c S ∧
        (2 : ℝ) ^ (((n - k : ℕ) : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
          ((c : ℝ) ^ 2 / (2 * Real.exp 1 * ((c : ℝ) + 1))) - 1 ≤ (S.card : ℝ) := by
  obtain ⟨S, hS, hgt⟩ := exists_evasive_F2_lt_pow hk hc hc2 hn
  refine ⟨S, hS, ?_⟩
  have hc_ge2 : 2 ≤ c := by omega
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hexp23 : Real.exp (2 / 3) < 2 := by
    have h := Real.exp_lt_two_add_div_two_sub (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 2)
    norm_num at h
    exact h
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (c - 1) := by
    have h1 : 1 ≤ c - 1 := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (c - 1) := pow_le_pow_right₀ (by norm_num) h1
  have hpow_fac : (c : ℝ) ^ c ≤ Real.exp 1 ^ c * (c.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (c : ℝ) (Nat.cast_nonneg c) c
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c.factorial),
      show (c : ℝ) = (c : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul] at h
    simpa using h
  have hchoose_fac : ((2 ^ k).choose (c + 1) : ℝ) * ((c + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (k * (c + 1)) := by
    have hnat : (2 ^ k).choose (c + 1) * (c + 1).factorial ≤ (2 ^ k) ^ (c + 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (2 ^ k) (c + 1)
    have hreal : ((2 ^ k).choose (c + 1) : ℝ) * ((c + 1).factorial : ℝ) ≤
        (((2 ^ k) ^ (c + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    refine hreal.trans_eq ?_
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  let A : ℝ := 2 * Real.exp (2 / 3) * ((c : ℝ) + 1) * ((2 ^ k).choose (c + 1) : ℝ)
  have hchoose_pos : 0 < ((2 ^ k).choose (c + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : c + 1 ≤ 2 ^ k)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_bound : A ≤ (2 : ℝ) ^ (k * (c + 1)) * (2 * Real.exp 1 / (c : ℝ)) ^ c := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity : 0 < (c : ℝ) ^ c)]
    have hfac_succ : ((c + 1).factorial : ℝ) = ((c : ℝ) + 1) * (c.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2c : (2 : ℝ) * (2 : ℝ) ^ (c - 1) = (2 : ℝ) ^ c := by
      conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
    calc A * (c : ℝ) ^ c
        = (2 * Real.exp (2 / 3)) * (((c : ℝ) + 1) * ((2 ^ k).choose (c + 1) : ℝ)) *
            (c : ℝ) ^ c := by dsimp [A]; ring
      _ ≤ (2 * (2 : ℝ) ^ (c - 1)) * (((c : ℝ) + 1) * ((2 ^ k).choose (c + 1) : ℝ)) *
            (Real.exp 1 ^ c * (c.factorial : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
            hpow_fac (by positivity) (by positivity)
          linarith
      _ = (2 * Real.exp 1) ^ c * (((2 ^ k).choose (c + 1) : ℝ) * ((c + 1).factorial : ℝ)) := by
          rw [mul_pow, ← h2c, hfac_succ]; ring
      _ ≤ (2 * Real.exp 1) ^ c * (2 : ℝ) ^ (k * (c + 1)) :=
          mul_le_mul_of_nonneg_left hchoose_fac (by positivity)
      _ = (2 : ℝ) ^ (k * (c + 1)) * (2 * Real.exp 1) ^ c := mul_comm _ _
  have hArpow : ((2 : ℝ) ^ (k * (c + 1)) * (2 * Real.exp 1 / (c : ℝ)) ^ c) ^
      (-(1 : ℝ) / (c : ℝ)) ≤ A ^ (-(1 : ℝ) / (c : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hA_pos hA_bound
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc_pos.le)
  have hArpow_simp : ((2 : ℝ) ^ (k * (c + 1)) * (2 * Real.exp 1 / (c : ℝ)) ^ c) ^
      (-(1 : ℝ) / (c : ℝ)) =
      (2 : ℝ) ^ (-((k * (c + 1) : ℕ) : ℝ) / (c : ℝ)) * ((c : ℝ) / (2 * Real.exp 1)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hp1 : ((2 : ℝ) ^ (k * (c + 1))) ^ (-(1 : ℝ) / (c : ℝ)) =
        (2 : ℝ) ^ (-((k * (c + 1) : ℕ) : ℝ) / (c : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hp2 : ((2 * Real.exp 1 / (c : ℝ)) ^ c) ^ (-(1 : ℝ) / (c : ℝ)) =
        (c : ℝ) / (2 * Real.exp 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (c : ℝ) * (-(1 : ℝ) / (c : ℝ)) = -1 by field_simp,
        Real.rpow_neg_one, inv_div]
    rw [hp1, hp2]
  rw [hArpow_simp] at hArpow
  have hexp_eq : ((k * (k + 1) : ℕ) : ℝ) / (c : ℝ) +
      (-((k * (c + 1) : ℕ) : ℝ) / (c : ℝ)) + (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) =
      ((n - k : ℕ) : ℝ) * (1 - (k : ℝ) / (c : ℝ)) := by
    rw [Nat.cast_sub hn.le]
    push_cast; field_simp; ring
  have hmain : (2 : ℝ) ^ (((n - k : ℕ) : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
      ((c : ℝ) ^ 2 / (2 * Real.exp 1 * ((c : ℝ) + 1))) ≤
      evasiveConstF2 k c * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
    rw [evasiveConstF2_apply]
    change _ ≤ ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
      A ^ (-(1 : ℝ) / (c : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))
    calc (2 : ℝ) ^ (((n - k : ℕ) : ℝ) * (1 - (k : ℝ) / (c : ℝ))) *
            ((c : ℝ) ^ 2 / (2 * Real.exp 1 * ((c : ℝ) + 1)))
        = ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
            ((2 : ℝ) ^ (-((k * (c + 1) : ℕ) : ℝ) / (c : ℝ)) * ((c : ℝ) / (2 * Real.exp 1))) *
            (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
          rw [← hexp_eq, Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
          field_simp
      _ ≤ ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
            A ^ (-(1 : ℝ) / (c : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hArpow (by positivity)) (by positivity)
  linarith

/-- Counterexample to the unguarded Stirling lower bound (`main.tex:375`) when $c \ge 2^k$: for
$(n, k, c) = (2, 1, 100)$ (satisfying $k \ge 1$, $c \ge k + 1 \ge 2$, and $n > k$), every subset
$S \subseteq \mathbb{F}_2^2$ has $|S| \le 4$, whereas the unguarded lower bound
$2^{(n - k)(1 - k / c)} \cdot \frac{c^2}{2e(c + 1)} - 1$ exceeds $15$. -/
theorem exists_evasive_F2_explicit_counterexample :
    1 ≤ (1 : ℕ) ∧ 1 + 1 ≤ (100 : ℕ) ∧ (1 : ℕ) < 2 ∧
      ∀ S : Finset (Fin 2 → ZMod 2),
        ¬ ((2 : ℝ) ^ (((2 - 1 : ℕ) : ℝ) * (1 - (1 : ℝ) / (100 : ℝ))) *
          ((100 : ℝ) ^ 2 / (2 * Real.exp 1 * ((100 : ℝ) + 1))) - 1 ≤ (S.card : ℝ)) := by
  refine ⟨le_rfl, by decide, by decide, fun S hS ↦ ?_⟩
  have hcard : (S.card : ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp [ZMod.card])
  have hexp1 : Real.exp 1 < 3 := by
    have h := Real.exp_lt_two_add_div_two_sub (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)
    norm_num at h; exact h
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (((2 - 1 : ℕ) : ℝ) * (1 - (1 : ℝ) / (100 : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hfrac : (16 : ℝ) < (100 : ℝ) ^ 2 / (2 * Real.exp 1 * ((100 : ℝ) + 1)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith [hexp1]
  have hprod : (16 : ℝ) < (2 : ℝ) ^ (((2 - 1 : ℕ) : ℝ) * (1 - (1 : ℝ) / (100 : ℝ))) *
      ((100 : ℝ) ^ 2 / (2 * Real.exp 1 * ((100 : ℝ) + 1))) := by nlinarith
  linarith

/-- Every $(r + 1)$-element subset $B \subseteq F^m$ ($r \le k \le m$) is contained in some
$k$-flat of $\mathrm{AG}(m, F)$. -/
private theorem exists_isKFlat_superset_finset {F : Type*} [Field F] {m r k : ℕ}
    (hrk : r ≤ k) (hkm : k ≤ m) {B : Finset (Fin m → F)} (hB : B.card = r + 1) :
    ∃ H : AffineSubspace F (Fin m → F), IsKFlat F k H ∧ ∀ x ∈ B, x ∈ H := by
  have hBne : (B : Set (Fin m → F)).Nonempty :=
    Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  let Baff : AffineSubspace F (Fin m → F) := affineSpan F (B : Set (Fin m → F))
  have hBaff_ne : Baff ≠ ⊥ := by
    rw [← AffineSubspace.nonempty_iff_ne_bot]
    obtain ⟨x, hx⟩ := hBne
    exact ⟨x, subset_affineSpan F _ hx⟩
  have hdim : Module.finrank F Baff.direction ≤ k := by
    dsimp [Baff]
    rw [direction_affineSpan]
    let p : B → (Fin m → F) := Subtype.val
    have hcard_p : Fintype.card B = r + 1 := by simpa using hB
    have hrange : Set.range p = (B : Set (Fin m → F)) := Subtype.range_coe
    rw [← hrange]
    exact (finrank_vectorSpan_range_le F p hcard_p).trans hrk
  obtain ⟨H, hH, hleH⟩ := exists_isKFlat_superset hBaff_ne hdim hkm
  exact ⟨H, hH, fun x hx ↦ hleH (subset_affineSpan F _ hx)⟩

/-- For $c \le k \le n$, every $(k, c)$-subspace evasive subset of $F^n$ has cardinality at most
$c$, since any $c + 1$ points span an affine subspace of dimension at most $c \le k$. -/
theorem card_le_of_isSubspaceEvasive_of_le {F : Type*} [Field F] {n k c : ℕ}
    (hc : c ≤ k) (hk : k ≤ n) {S : Finset (Fin n → F)} (hS : IsSubspaceEvasive F k c S) :
    S.card ≤ c := by
  by_contra hgt
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (by omega : c + 1 ≤ S.card)
  obtain ⟨H, hH, hAH⟩ := exists_isKFlat_superset_finset hc hk hAcard
  have hA_inter : A ⊆ flatInter S H := fun x hx ↦ mem_flatInter.mpr ⟨hAS hx, hAH x hx⟩
  have hcard_le : c + 1 ≤ (flatInter S H).card := hAcard ▸ Finset.card_le_card hA_inter
  have hev := (isSubspaceEvasive_iff.mp hS) H hH
  have hreal : ((c + 1 : ℕ) : ℝ) ≤ ((flatInter S H).card : ℝ) := by exact_mod_cast hcard_le
  push_cast at hreal
  linarith

/-- General improved alteration lower bound on $(k, c)$-subspace evasive sets in $\mathrm{AG}(n, q)$
for $q > 2$: for $k \ge 1$, $k + 1 \le c < |F|^k$, and $n > k$, there exists a $(k, c)$-subspace
evasive subset of $F^n$ ($|F| > 2$) of size at least
$\lfloor K(|F|, k, c) \cdot |F|^{n(1 - k / c)} \rfloor - 1$. -/
theorem exists_evasive_Fq (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) {n k c : ℕ} (hk : 1 ≤ k) (hc : k + 1 ≤ c)
    (hc2 : c < Fintype.card F ^ k) (hn : k < n) :
    ∃ S : Finset (Fin n → F),
      IsSubspaceEvasive F k c S ∧
        (⌊evasiveConstFq (Fintype.card F) k c *
          (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))⌋ : ℝ) - 1 ≤
          (S.card : ℝ) := by
  let q := Fintype.card F
  have hq_gt2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let α : ℝ := 2 * Real.exp (1 / ((q : ℝ) - 2))
  have hα : 1 ≤ α := by
    have : (1 : ℝ) ≤ Real.exp (1 / ((q : ℝ) - 2)) :=
      Real.one_le_exp (div_nonneg zero_le_one (by linarith))
    dsimp [α]; linarith
  have hqb : ((qBinom q n k : ℕ) : ℝ) < (q : ℝ) ^ ((n - k) * k) * α := by
    have h1 := qBinom_lt_of_two_lt hq n (by omega : 0 < k)
    dsimp [α]
    have hexp_pos : 0 < (q : ℝ) ^ ((n - k) * k) * Real.exp (1 / ((q : ℝ) - 2)) := by positivity
    linarith
  obtain ⟨S, hS, hgt⟩ := exists_evasive_alteration (F := F) hk hc hc2 hn hα hqb
  refine ⟨S, hS, ?_⟩
  have h2_le_q : (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) ≤
      (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hq_gt2.le (by positivity)
  have hK_le : evasiveConstFq q k c ≤
      ((c : ℝ) / ((c : ℝ) + 1)) * (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
        (α * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)) ^ (-(1 : ℝ) / (c : ℝ)) := by
    rw [evasiveConstFq_apply]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2_le_q (by positivity)) (by positivity)
  have hmul_le : evasiveConstFq q k c * (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
      ((c : ℝ) / ((c : ℝ) + 1)) * (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
        (α * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)) ^ (-(1 : ℝ) / (c : ℝ)) *
        (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) :=
    mul_le_mul_of_nonneg_right hK_le (by positivity)
  have hfl := Int.floor_le
    (evasiveConstFq q k c * (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))))
  linarith

/-! ### Uniform Positive-Constant Bounds and Guruswami's Theorem -/

/-- Singleton $\{0\}$ in $F^n$ is $(k, c)$-subspace evasive for every $c \ge 1$. -/
private theorem isSubspaceEvasive_singleton_zero (F : Type*) [Field F] {n k c : ℕ}
    (hc : 1 ≤ c) :
    IsSubspaceEvasive F k c ({0} : Finset (Fin n → F)) :=
  isSubspaceEvasive_of_card_le (by simpa using (by exact_mod_cast hc : (1 : ℝ) ≤ c))

/-- Uniform improved lower bound on $(k, c)$-subspace evasive sets over any finite field $F$:
for $k \ge 1$ and $c \ge k + 1$, there exists a constant $K > 0$ independent of $n$ such that for
every $n > k$, $F^n$ contains a $(k, c)$-subspace evasive set of size at least
$K \cdot |F|^{n(1 - k / c)}$. -/
theorem exists_evasive_general (F : Type*) [Field F] [Fintype F] {k c : ℕ}
    (hk : 1 ≤ k) (hc : k + 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, k < n →
      ∃ S : Finset (Fin n → F),
        IsSubspaceEvasive F k c S ∧
          K * (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤ (S.card : ℝ) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  by_cases hc2 : c < q ^ k
  · let α : ℝ := if q = 2 then 2 * Real.exp (2 / 3) else Real.exp (1 / ((q : ℝ) - 2))
    have hα : 1 ≤ α := by
      dsimp [α]
      split_ifs with hqeq
      · have : (1 : ℝ) ≤ Real.exp (2 / 3) := Real.one_le_exp (by positivity)
        linarith
      · have hq_gt2 : (2 : ℝ) < q := by exact_mod_cast (by omega : 2 < q)
        exact Real.one_le_exp (div_nonneg zero_le_one (by linarith))
    have hα_pos : 0 < α := by linarith
    have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    let K₀ : ℝ := ((c : ℝ) / ((c : ℝ) + 1)) * (q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / (c : ℝ)) *
      (α * ((c : ℝ) + 1) * ((q ^ k).choose (c + 1) : ℝ)) ^ (-(1 : ℝ) / (c : ℝ))
    have hK₀_pos : 0 < K₀ := by
      have hch : 0 < ((q ^ k).choose (c + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : c + 1 ≤ q ^ k)
      dsimp [K₀]; positivity
    refine ⟨min (K₀ / 2) (1 / 2), by positivity, fun {n} hn ↦ ?_⟩
    have hqb : ((qBinom q n k : ℕ) : ℝ) < (q : ℝ) ^ ((n - k) * k) * α := by
      dsimp [α]
      split_ifs with hqeq
      · rw [hqeq, Nat.cast_ofNat]
        calc ((qBinom 2 n k : ℕ) : ℝ)
            < (2 : ℝ) ^ ((n - k) * k + 1) * Real.exp (2 / 3) := qBinom_two_lt n k
          _ = (2 : ℝ) ^ ((n - k) * k) * (2 * Real.exp (2 / 3)) := by rw [pow_succ]; ring
      · exact qBinom_lt_of_two_lt (by omega : 2 < q) n (by omega : 0 < k)
    let X : ℝ := (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))
    have hX_nonneg : 0 ≤ X := by dsimp [X]; positivity
    by_cases hbig : 2 ≤ K₀ * X
    · obtain ⟨S, hS, hgt⟩ := exists_evasive_alteration (F := F) hk hc hc2 hn hα hqb
      refine ⟨S, hS, ?_⟩
      have hmin : min (K₀ / 2) (1 / 2) * X ≤ (K₀ / 2) * X :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hX_nonneg
      change K₀ * X - 1 < (S.card : ℝ) at hgt
      linarith
    · push Not at hbig
      refine ⟨{0}, isSubspaceEvasive_singleton_zero F (by omega), ?_⟩
      rw [Finset.card_singleton, Nat.cast_one]
      have hmin : min (K₀ / 2) (1 / 2) * X ≤ (K₀ / 2) * X :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hX_nonneg
      linarith
  · push Not at hc2
    refine ⟨1, zero_lt_one, fun {n} _ ↦ ⟨Finset.univ, isSubspaceEvasive_univ hc2, ?_⟩⟩
    rw [one_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hexp : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) ≤ (n : ℝ) := by
      have : 0 ≤ (k : ℝ) / (c : ℝ) := by positivity
      nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp).trans_eq (by
      rw [Real.rpow_natCast, Nat.cast_pow])

/-- Uniform positive-constant evasive-set lower bound over $\mathbb{F}_2$ valid for all $k \ge 1$,
all $c \ge 1$, and all dimensions $n \in \mathbb{N}$. -/
theorem exists_evasive_F2_pos_const {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      ∃ S : Finset (Fin n → ZMod 2),
        IsSubspaceEvasive (ZMod 2) k c S ∧
          K * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤ (S.card : ℝ) := by
  by_cases hck : c ≤ k
  · refine ⟨1, zero_lt_one, fun n ↦ ⟨{0}, isSubspaceEvasive_singleton_zero (ZMod 2) hc, ?_⟩⟩
    rw [one_mul, Finset.card_singleton, Nat.cast_one]
    have hdiv : 1 ≤ (k : ℝ) / (c : ℝ) := by
      rw [one_le_div (by positivity : (0 : ℝ) < c)]
      exact_mod_cast hck
    have hexp : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
  · have hck1 : k + 1 ≤ c := by omega
    obtain ⟨K₁, hK₁, hgen⟩ := exists_evasive_general (ZMod 2) hk hck1
    let K : ℝ := min K₁ ((2 : ℝ) ^ (-(k : ℝ)))
    refine ⟨K, by positivity, fun n ↦ ?_⟩
    by_cases hkn : k < n
    · obtain ⟨S, hS, hScard⟩ := hgen hkn
      rw [ZMod.card, Nat.cast_ofNat] at hScard
      refine ⟨S, hS, (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hScard⟩
    · push Not at hkn
      refine ⟨{0}, isSubspaceEvasive_singleton_zero (ZMod 2) hc, ?_⟩
      rw [Finset.card_singleton, Nat.cast_one]
      have hexp : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) ≤ (k : ℝ) := by
        have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
        have h1 : 1 - (k : ℝ) / (c : ℝ) ≤ 1 := by
          have : 0 ≤ (k : ℝ) / (c : ℝ) := by positivity
          linarith
        nlinarith
      calc K * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))
          ≤ (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (k : ℝ) :=
            mul_le_mul (min_le_right _ _)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
              (by positivity) (by positivity)
        _ = 1 := by rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]

/-- Guruswami's lower bound on $(k, c)$-subspace evasive sets: for every $k \in \mathbb{N}$ and
$c \ge 1$ over any finite field $F$, there exists a constant $C > 0$ independent of $n$ such that
$F^n$ contains a $(k, c)$-subspace evasive set of size at least $C \cdot |F|^{n(1 - 2k / c)}$. -/
theorem guruswami_evasive (F : Type*) [Field F] [Fintype F] (k : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∃ S : Finset (Fin n → F),
        IsSubspaceEvasive F k c S ∧
          C * (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - (2 * (k : ℝ)) / (c : ℝ))) ≤ (S.card : ℝ) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · refine ⟨1, zero_lt_one, fun n ↦ ⟨Finset.univ, isSubspaceEvasive_univ (by simpa using hc), ?_⟩⟩
    simp [Real.rpow_natCast]
  · by_cases hc2k : c ≤ 2 * k
    · refine ⟨1, zero_lt_one, fun n ↦ ⟨{0}, isSubspaceEvasive_singleton_zero F hc, ?_⟩⟩
      rw [one_mul, Finset.card_singleton, Nat.cast_one]
      have hdiv : 1 ≤ (2 * (k : ℝ)) / (c : ℝ) := by
        rw [one_le_div (by positivity : (0 : ℝ) < c)]
        exact_mod_cast hc2k
      have hexp : (n : ℝ) * (1 - (2 * (k : ℝ)) / (c : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
      exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 hexp
    · have hck1 : k + 1 ≤ c := by omega
      obtain ⟨K₁, hK₁, hgen⟩ := exists_evasive_general F hk hck1
      let C : ℝ := min K₁ ((q : ℝ) ^ (-(k : ℝ)))
      have hq_pos : (0 : ℝ) < q := by positivity
      refine ⟨C, by positivity, fun n ↦ ?_⟩
      by_cases hkn : k < n
      · obtain ⟨S, hS, hScard⟩ := hgen hkn
        refine ⟨S, hS, ?_⟩
        have hexp_le : (n : ℝ) * (1 - (2 * (k : ℝ)) / (c : ℝ)) ≤
            (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          have : (k : ℝ) / (c : ℝ) ≤ (2 * (k : ℝ)) / (c : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        calc C * (q : ℝ) ^ ((n : ℝ) * (1 - (2 * (k : ℝ)) / (c : ℝ)))
            ≤ K₁ * (q : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) :=
              mul_le_mul (min_le_left _ _)
                (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le)
                (by positivity) hK₁.le
          _ ≤ (S.card : ℝ) := hScard
      · push Not at hkn
        refine ⟨{0}, isSubspaceEvasive_singleton_zero F hc, ?_⟩
        rw [Finset.card_singleton, Nat.cast_one]
        have hexp : (n : ℝ) * (1 - (2 * (k : ℝ)) / (c : ℝ)) ≤ (k : ℝ) := by
          have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
          have h1 : 1 - (2 * (k : ℝ)) / (c : ℝ) ≤ 1 := by
            have : 0 ≤ (2 * (k : ℝ)) / (c : ℝ) := by positivity
            linarith
          nlinarith
        calc C * (q : ℝ) ^ ((n : ℝ) * (1 - (2 * (k : ℝ)) / (c : ℝ)))
            ≤ (q : ℝ) ^ (-(k : ℝ)) * (q : ℝ) ^ (k : ℝ) :=
              mul_le_mul (min_le_right _ _)
                (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp)
                (by positivity) (by positivity)
          _ = 1 := by rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]

/-- Non-forcing consequence of Guruswami's evasive-set bound in $\mathrm{AG}(n, 2)$: for any fixed
$k \in \mathbb{N}$ and $t > 1$, there exists $C > 0$ such that $[n, m] \not\to [k, t]$ whenever
$m \le C \cdot 2^{n(1 - 2k / (t - 1))}$. -/
theorem intro_evasive_cor (k : ℕ) {t : ℕ} (ht : 1 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ},
      (m : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) * (1 - (2 * (k : ℝ)) / ((t : ℝ) - 1))) →
        ¬ IsForcing (ZMod 2) n m k t := by
  obtain ⟨C, hC, hGuru⟩ := guruswami_evasive (ZMod 2) k (c := t - 1) (by omega)
  refine ⟨C, hC, fun {n m} hm ↦ ?_⟩
  obtain ⟨S₀, hS₀_ev, hS₀_card⟩ := hGuru n
  have ht_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [ZMod.card, Nat.cast_ofNat, ht_sub] at hS₀_card
  have hm_le : m ≤ S₀.card := by
    have : (m : ℝ) ≤ (S₀.card : ℝ) := hm.trans hS₀_card
    exact Nat.cast_le.mp this
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
  have hS_ev : IsSubspaceEvasive (ZMod 2) k ((t - 1 : ℕ) : ℝ) S := hS₀_ev.mono hS_sub
  have hlt : ((t - 1 : ℕ) : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : t - 1 < t)
  have hnf := not_isForcing_of_isSubspaceEvasive hlt hS_ev
  rwa [hS_card] at hnf

/-! ### Sudakov–Tomon Upper Bound on Subspace-Evasive Sets -/

/-- Sum of popular-difference pair counts over all nonzero vectors in $F^m$ equals
$|A|(|A| - 1)$. -/
private theorem sum_add_mem_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (A : Finset (Fin m → F)) :
    ∑ v ∈ Finset.univ.erase (0 : Fin m → F), (A.filter (fun x ↦ x + v ∈ A)).card =
      A.card * (A.card - 1) := by
  have hswap : ∑ v ∈ Finset.univ.erase (0 : Fin m → F), (A.filter (fun x ↦ x + v ∈ A)).card =
      ∑ x ∈ A, ((Finset.univ.erase (0 : Fin m → F)).filter (fun v ↦ x + v ∈ A)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ x ∈ A,
      ((Finset.univ.erase (0 : Fin m → F)).filter (fun v ↦ x + v ∈ A)).card = A.card - 1 := by
    intro x hx
    have hbij : ((Finset.univ.erase (0 : Fin m → F)).filter (fun v ↦ x + v ∈ A)).card =
        (A.erase x).card := by
      refine Finset.card_bij (fun v _ ↦ x + v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h)
          (fun y hy ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_erase] at hv
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hv.1.1 (by simpa using heq), hv.2⟩
      · rw [Finset.mem_erase] at hy
        refine ⟨y - x, ?_, add_sub_cancel x y⟩
        rw [Finset.mem_filter, Finset.mem_erase]
        exact ⟨⟨sub_ne_zero.mpr hy.1, Finset.mem_univ _⟩, by rw [add_sub_cancel]; exact hy.2⟩
    rw [hbij, Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Single-step popular-line quotient reduction: given $A \subseteq F^m$ ($m \ge 1$) with
$|A| \ge 2$, there exist a surjective linear map $\pi_1 : F^m \to F^{m - 1}$ and a subset
$A' \subseteq F^{m - 1}$ of size at least $|A|(|A| - 1) / |F|^{m + 1}$ whose fibers in $A$ each
have size at least $2$. -/
private theorem popular_line_step {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    {A : Finset (Fin m → F)} (hA : 2 ≤ A.card) :
    ∃ (π₁ : (Fin m → F) →ₗ[F] (Fin (m - 1) → F)) (A' : Finset (Fin (m - 1) → F)),
      Function.Surjective π₁ ∧
      (∀ z ∈ A', 2 ≤ (by classical exact (A.filter (fun y ↦ π₁ y = z)).card)) ∧
      ((A.card : ℝ) * ((A.card : ℝ) - 1)) / ((Fintype.card F : ℝ) ^ (m + 1)) ≤ (A'.card : ℝ) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let U : Finset (Fin m → F) := Finset.univ.erase 0
  have hUcard : U.card = q ^ m - 1 := by simp [U, q]
  have hqm_ge2 : 2 ≤ q ^ m := calc
    2 ≤ q := hq2
    _ = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  have hUpos : 0 < U.card := by omega
  have hex_v : ∃ v ∈ U,
      ((A.card : ℝ) * ((A.card : ℝ) - 1)) / (U.card : ℝ) ≤
        ((A.filter (fun x ↦ x + v ∈ A)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ v ∈ U, ((A.filter (fun x ↦ x + v ∈ A)).card : ℝ) <
        ∑ _v ∈ U, (((A.card : ℝ) * ((A.card : ℝ) - 1)) / (U.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hUpos) hall
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hsum_lt
    have hsum_eq : ∑ v ∈ U, ((A.filter (fun x ↦ x + v ∈ A)).card : ℝ) =
        (A.card : ℝ) * ((A.card : ℝ) - 1) := by
      have hnat := sum_add_mem_erase_zero A
      have hcast : (∑ v ∈ U, ((A.filter (fun x ↦ x + v ∈ A)).card : ℝ)) =
          ((A.card * (A.card - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
    linarith
  obtain ⟨v, hvU, hv_ge⟩ := hex_v
  have hv : v ≠ 0 := Finset.ne_of_mem_erase hvU
  let W : Submodule F (Fin m → F) := Submodule.span F ({v} : Set (Fin m → F))
  have hWdim : Module.finrank F W = 1 := finrank_span_singleton hv
  have hQdim : Module.finrank F ((Fin m → F) ⧸ W) = Module.finrank F (Fin (m - 1) → F) := by
    have hq_add := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun F, hWdim] at hq_add
    rw [Module.finrank_fin_fun F]
    omega
  let e : ((Fin m → F) ⧸ W) ≃ₗ[F] (Fin (m - 1) → F) := LinearEquiv.ofFinrankEq _ _ hQdim
  let π₁ : (Fin m → F) →ₗ[F] (Fin (m - 1) → F) := e.toLinearMap.comp W.mkQ
  have hπ₁_surj : Function.Surjective π₁ := e.surjective.comp (Submodule.mkQ_surjective W)
  have hπ₁_eq : ∀ x y : Fin m → F, π₁ x = π₁ y ↔ x - y ∈ W := by
    intro x y
    dsimp [π₁]
    rw [e.injective.eq_iff, Submodule.Quotient.eq, ← neg_sub y x, Submodule.neg_mem_iff]
  let A' : Finset (Fin (m - 1) → F) :=
    Finset.univ.filter (fun z ↦ 2 ≤ (A.filter (fun y ↦ π₁ y = z)).card)
  let P : Finset (Fin m → F) := A.filter (fun x ↦ x + v ∈ A)
  have hP_to_A' : ∀ x ∈ P, π₁ x ∈ A' := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hx_ne : x ≠ x + v := fun h ↦ hv (by simpa using h.symm)
    have hπ_add : π₁ (x + v) = π₁ x :=
      (hπ₁_eq (x + v) x).mpr (by rw [add_sub_cancel_left]; exact Submodule.subset_span rfl)
    have hsub : ({x, x + v} : Finset (Fin m → F)) ⊆ A.filter (fun y ↦ π₁ y = π₁ x) := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | rfl
      · exact ⟨hx.1, rfl⟩
      · exact ⟨hx.2, hπ_add⟩
    calc 2 = ({x, x + v} : Finset (Fin m → F)).card := (Finset.card_pair hx_ne).symm
      _ ≤ (A.filter (fun y ↦ π₁ y = π₁ x)).card := Finset.card_le_card hsub
  have hfiber_le : ∀ z : Fin (m - 1) → F, (P.filter (fun x ↦ π₁ x = z)).card ≤ q := by
    intro z
    obtain ⟨x₀, rfl⟩ := hπ₁_surj z
    have hsub : P.filter (fun x ↦ π₁ x = π₁ x₀) ⊆
        (Finset.univ : Finset F).image (fun c : F ↦ x₀ + c • v) := by
      intro x hx
      have hmemW : x - x₀ ∈ W := (hπ₁_eq x x₀).mp (Finset.mem_filter.mp hx).2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemW
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, by rw [hc, add_sub_cancel]⟩
    calc (P.filter (fun x ↦ π₁ x = π₁ x₀)).card
        ≤ ((Finset.univ : Finset F).image (fun c : F ↦ x₀ + c • v)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset F).card := Finset.card_image_le
      _ = q := Finset.card_univ
  have hP_le : P.card ≤ A'.card * q := by
    have hsub : P ⊆ A'.biUnion (fun z ↦ P.filter (fun x ↦ π₁ x = z)) := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨π₁ x, hP_to_A' x hx, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    calc P.card ≤ (A'.biUnion (fun z ↦ P.filter (fun x ↦ π₁ x = z))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ A', (P.filter (fun x ↦ π₁ x = z)).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ A', q := Finset.sum_le_sum fun z _ ↦ hfiber_le z
      _ = A'.card * q := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨π₁, A', hπ₁_surj, ?_, ?_⟩
  · intro z hz
    convert (Finset.mem_filter.mp hz).2
  · have hU_le : (U.card : ℝ) ≤ (q : ℝ) ^ m := by
      rw [hUcard]
      have : q ^ m - 1 ≤ q ^ m := Nat.sub_le _ _
      exact_mod_cast this
    have hP_ge : ((A.card : ℝ) * ((A.card : ℝ) - 1)) / ((q : ℝ) ^ m) ≤ (P.card : ℝ) := by
      refine (div_le_div_of_nonneg_left ?_ (by positivity) hU_le).trans hv_ge
      have : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
      nlinarith
    have hP_leR : (P.card : ℝ) ≤ (A'.card : ℝ) * (q : ℝ) := by exact_mod_cast hP_le
    rw [pow_succ, div_mul_eq_div_div, div_le_iff₀ (by positivity : (0 : ℝ) < q)]
    exact hP_ge.trans hP_leR

/-- Iterated $d$-step popular-line reduction producing fibers of size at least $2^d$. -/
private theorem iterated_popular_lines {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {ε : ℝ} {S : Finset (Fin n → F)}
    (hS : (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - ε)) ≤ (S.card : ℝ)) :
    ∀ j : ℕ, j ≤ n → (2 : ℝ) ^ j * ε ≤ 1 / 2 →
      2 * (2 * (Fintype.card F : ℝ)) ^ (2 ^ j - 1) ≤ (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) →
      ∃ (π : (Fin n → F) →ₗ[F] (Fin (n - j) → F)) (Aj : Finset (Fin (n - j) → F)),
        Function.Surjective π ∧
        (∀ z ∈ Aj, 2 ^ j ≤ (by classical exact (S.filter (fun x ↦ π x = z)).card)) ∧
        (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - (2 : ℝ) ^ j * ε)) ≤
          (2 * (Fintype.card F : ℝ)) ^ (2 ^ j - 1) * (Aj.card : ℝ)
  | 0, _, _, _ => by
    classical
    refine ⟨LinearMap.id (R := F), S, Function.surjective_id, ?_, ?_⟩
    · intro z hz
      have hsub : ({z} : Finset (Fin n → F)) ⊆
          S.filter (fun x ↦ LinearMap.id (R := F) x = z) := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_filter.mpr ⟨hz, rfl⟩
      simpa using Finset.card_le_card hsub
    · simpa using hS
  | j + 1, hj1, hεj1, hlarge => by
    classical
    let q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hq_pos : (0 : ℝ) < q := by positivity
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hj_le : j ≤ n := by omega
    have hεj : (2 : ℝ) ^ j * ε ≤ 1 / 2 := by
      by_cases hε_pos : 0 ≤ ε
      · have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
        exact (mul_le_mul_of_nonneg_right hle hε_pos).trans hεj1
      · linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
          (le_of_not_ge hε_pos)]
    have hpow2_le : 2 ^ j - 1 ≤ 2 ^ (j + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ j)) 1
    have h2q_le : (2 * (q : ℝ)) ^ (2 ^ j - 1) ≤ (2 * (q : ℝ)) ^ (2 ^ (j + 1) - 1) :=
      pow_le_pow_right₀ (by linarith) hpow2_le
    have hlarge_j : 2 * (2 * (q : ℝ)) ^ (2 ^ j - 1) ≤ (q : ℝ) ^ ((n : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left h2q_le (by norm_num : (0 : ℝ) ≤ 2)).trans hlarge
    obtain ⟨π, Aj, hπ_surj, hAd_fib_prev, hAj_card⟩ :=
      iterated_popular_lines hS j hj_le hεj hlarge_j
    have hAj_ge2 : 2 ≤ Aj.card := by
      have hexp_ge : (n : ℝ) / 2 ≤ (n : ℝ) * (1 - (2 : ℝ) ^ j * ε) := by
        have : 1 / 2 ≤ 1 - (2 : ℝ) ^ j * ε := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hq_ge_half : (q : ℝ) ^ ((n : ℝ) / 2) ≤ (q : ℝ) ^ ((n : ℝ) * (1 - (2 : ℝ) ^ j * ε)) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge
      have hprod_ge : 2 * (2 * (q : ℝ)) ^ (2 ^ j - 1) ≤
          (2 * (q : ℝ)) ^ (2 ^ j - 1) * (Aj.card : ℝ) :=
        (hlarge_j.trans hq_ge_half).trans hAj_card
      have hpos : (0 : ℝ) < (2 * (q : ℝ)) ^ (2 ^ j - 1) := by positivity
      have hreal : (2 : ℝ) ≤ (Aj.card : ℝ) := by
        nlinarith
      exact_mod_cast hreal
    have hm_pos : 1 ≤ n - j := by omega
    obtain ⟨π₁, A', hπ₁_surj, hA'_fib, hA'_card⟩ := popular_line_step hm_pos hAj_ge2
    refine ⟨π₁.comp π, A', hπ₁_surj.comp hπ_surj, ?_, ?_⟩
    · intro z hz
      have h2z : 2 ≤ (Aj.filter (fun y ↦ π₁ y = z)).card := by
        convert hA'_fib z hz
      let Fz := Aj.filter (fun y ↦ π₁ y = z)
      have hsub : Fz.biUnion (fun y ↦ S.filter (fun x ↦ π x = y)) ⊆
          S.filter (fun x ↦ (π₁.comp π) x = z) := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨y, hyFz, hxS⟩ := hx
        rw [Finset.mem_filter] at hyFz hxS ⊢
        exact ⟨hxS.1, by rw [LinearMap.comp_apply, hxS.2, hyFz.2]⟩
      have hdisj : (Fz : Set (Fin (n - j) → F)).PairwiseDisjoint
          (fun y ↦ S.filter (fun x ↦ π x = y)) := by
        intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
      have hcard_bi : 2 ^ (j + 1) ≤
          (Fz.biUnion (fun y ↦ S.filter (fun x ↦ π x = y))).card := by
        rw [Finset.card_biUnion hdisj]
        calc 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
          _ ≤ Fz.card * 2 ^ j := Nat.mul_le_mul_right _ h2z
          _ = ∑ _y ∈ Fz, 2 ^ j := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ Fz, (S.filter (fun x ↦ π x = y)).card :=
              Finset.sum_le_sum fun y hy ↦ by
                convert hAd_fib_prev y (Finset.mem_filter.mp hy).1
      convert hcard_bi.trans (Finset.card_le_card hsub)
    · have hAj_sq : (Aj.card : ℝ) ^ 2 / 2 ≤ (Aj.card : ℝ) * ((Aj.card : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ (Aj.card : ℝ) := by exact_mod_cast hAj_ge2
        nlinarith
      have h2pow_id : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + (2 ^ j - 1) + 1 := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hsucc : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
        omega
      have hstep1 : ((2 * (q : ℝ)) ^ (2 ^ j - 1) * (Aj.card : ℝ)) ^ 2 /
          ((q : ℝ) ^ (n - j)) ≤ (2 * (q : ℝ)) ^ (2 ^ (j + 1) - 1) * (A'.card : ℝ) := by
        have ha' : (Aj.card : ℝ) ^ 2 / (2 * (q : ℝ) * (q : ℝ) ^ (n - j)) ≤ (A'.card : ℝ) := by
          have hqpow_succ : (q : ℝ) ^ (n - j + 1) = (q : ℝ) * (q : ℝ) ^ (n - j) :=
            pow_succ' (q : ℝ) (n - j)
          calc (Aj.card : ℝ) ^ 2 / (2 * (q : ℝ) * (q : ℝ) ^ (n - j))
              = ((Aj.card : ℝ) ^ 2 / 2) / ((q : ℝ) ^ (n - j + 1)) := by
                rw [hqpow_succ]; field_simp
            _ ≤ ((Aj.card : ℝ) * ((Aj.card : ℝ) - 1)) / ((q : ℝ) ^ (n - j + 1)) :=
                div_le_div_of_nonneg_right hAj_sq (by positivity)
            _ ≤ (A'.card : ℝ) := hA'_card
        calc ((2 * (q : ℝ)) ^ (2 ^ j - 1) * (Aj.card : ℝ)) ^ 2 / ((q : ℝ) ^ (n - j))
            = (2 * (q : ℝ)) ^ (2 ^ (j + 1) - 1) *
                ((Aj.card : ℝ) ^ 2 / (2 * (q : ℝ) * (q : ℝ) ^ (n - j))) := by
              rw [h2pow_id, pow_add, pow_add, pow_one]; field_simp
          _ ≤ (2 * (q : ℝ)) ^ (2 ^ (j + 1) - 1) * (A'.card : ℝ) :=
              mul_le_mul_of_nonneg_left ha' (by positivity)
      have hsq_ge : ((q : ℝ) ^ ((n : ℝ) * (1 - (2 : ℝ) ^ j * ε))) ^ 2 ≤
          ((2 * (q : ℝ)) ^ (2 ^ j - 1) * (Aj.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hAj_card 2
      have hqn_le : (q : ℝ) ^ (n - j) ≤ (q : ℝ) ^ (n : ℝ) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
        exact_mod_cast Nat.sub_le n j
      calc (q : ℝ) ^ ((n : ℝ) * (1 - (2 : ℝ) ^ (j + 1) * ε))
          = ((q : ℝ) ^ ((n : ℝ) * (1 - (2 : ℝ) ^ j * ε))) ^ 2 / (q : ℝ) ^ (n : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le, ← Real.rpow_sub hq_pos]
              congr 1; push_cast; ring
        _ ≤ ((q : ℝ) ^ ((n : ℝ) * (1 - (2 : ℝ) ^ j * ε))) ^ 2 / ((q : ℝ) ^ (n - j)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hqn_le
        _ ≤ ((2 * (q : ℝ)) ^ (2 ^ j - 1) * (Aj.card : ℝ)) ^ 2 / ((q : ℝ) ^ (n - j)) :=
              div_le_div_of_nonneg_right hsq_ge (by positivity)
        _ ≤ (2 * (q : ℝ)) ^ (2 ^ (j + 1) - 1) * (A'.card : ℝ) := hstep1

/-- Preimage of a $(k - d)$-flat in $F^{n - d}$ under a surjective linear map
$\pi : F^n \to F^{n - d}$ ($d \le k \le n$) is a $k$-flat in $F^n$. -/
private theorem exists_preimage_isKFlat {F : Type*} [Field F] {n d k : ℕ}
    (hdk : d ≤ k) (hkn : k ≤ n) {π : (Fin n → F) →ₗ[F] (Fin (n - d) → F)}
    (hπ : Function.Surjective π) {H' : AffineSubspace F (Fin (n - d) → F)}
    (hH' : IsKFlat F (k - d) H') :
    ∃ H : AffineSubspace F (Fin n → F),
      IsKFlat F k H ∧ ∀ u : Fin n → F, π u ∈ H' → u ∈ H := by
  obtain ⟨W', y, hW'dim, rfl⟩ := hH'.exists_eq_cosetFlat
  obtain ⟨x, rfl⟩ := hπ y
  let W : Submodule F (Fin n → F) := W'.comap π
  have hker_dim : Module.finrank F (LinearMap.ker π) = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, Module.finrank_fin_fun F,
      Module.finrank_fin_fun F] at hrn
    omega
  let πW : W →ₗ[F] W' :=
    { toFun := fun v ↦ ⟨π v.1, v.2⟩
      map_add' := fun u v ↦ Subtype.ext (π.map_add u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (π.map_smul c v.1) }
  have hπW_surj : Function.Surjective πW := by
    rintro ⟨w', hw'⟩
    obtain ⟨u, rfl⟩ := hπ w'
    exact ⟨⟨u, hw'⟩, rfl⟩
  let kerEquiv : LinearMap.ker π ≃ₗ[F] LinearMap.ker πW :=
    { toFun := fun u ↦ ⟨⟨u.1, by change π u.1 ∈ W'; rw [u.2]; exact W'.zero_mem⟩,
        Subtype.ext u.2⟩
      invFun := fun v ↦ ⟨v.1.1, congrArg Subtype.val v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hWdim : Module.finrank F W = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πW
    rw [LinearMap.range_eq_top.mpr hπW_surj, finrank_top, hW'dim, ← kerEquiv.finrank_eq,
      hker_dim] at hrn
    omega
  refine ⟨cosetFlat W x, isKFlat_cosetFlat_iff.mpr hWdim, fun u hu ↦ ?_⟩
  rw [mem_cosetFlat_iff] at hu ⊢
  change π (u - x) ∈ W'
  rwa [π.map_sub]

/-- Theorem 1.3 (Sudakov and Tomon, `main.tex`, lines 151–153): for $k \ge 1$, if $n$ is
sufficiently large with respect to $k$, then for every finite field $F$, every
$\varepsilon \in (0, 0.05)$, and every $S \subseteq F^n$ of size at least
$|F|^{n(1 - \varepsilon)}$, $S$ is not
$(k, (k - \log_2(1 / \varepsilon)) / (8\varepsilon))$-subspace evasive. -/
theorem sudakov_tomon_not_evasive {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F] {ε : ℝ},
      0 < ε → ε < 0.05 → ∀ {n : ℕ}, N ≤ n → ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((n : ℝ) * (1 - ε)) ≤ (S.card : ℝ) →
          ¬ IsSubspaceEvasive F k (((k : ℝ) - Real.logb 2 (1 / ε)) / (8 * ε)) S := by
  refine ⟨2 * (2 * (2 ^ k) + (k + 2)), fun F _ _ {ε} hε0 hε1 {n} hn S hScard hev ↦ ?_⟩
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  by_cases hlog : (k : ℝ) - Real.logb 2 (1 / ε) ≤ 0
  · have hkn : k ≤ n := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) :=
        (Real.one_le_rpow hq_ge1 (mul_nonneg (Nat.cast_nonneg n) (by linarith))).trans hScard
      have : 1 ≤ S.card := by exact_mod_cast h1
      omega)
    obtain ⟨x, hxS⟩ := hSne
    obtain ⟨H, hH, hxH⟩ := exists_isKFlat_mem hkn x
    have hcard_pos : 1 ≤ (flatInter S H).card :=
      Finset.card_pos.mpr ⟨x, mem_flatInter.mpr ⟨hxS, hxH⟩⟩
    have hevH := (isSubspaceEvasive_iff.mp hev) H hH
    have hneg : ((k : ℝ) - Real.logb 2 (1 / ε)) / (8 * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog (by positivity)
    have h1 : (1 : ℝ) ≤ ((flatInter S H).card : ℝ) := by exact_mod_cast hcard_pos
    linarith
  · push Not at hlog
    let d : ℕ := Nat.floor (Real.logb 2 (1 / (2 * ε)))
    have h1_lt_inv2ε : 1 < 1 / (2 * ε) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have hlog_pos : 0 < Real.logb 2 (1 / (2 * ε)) := by
      rw [← Real.logb_one (b := 2)]
      exact (Real.logb_lt_logb_iff (by norm_num) zero_lt_one (by positivity)).mpr h1_lt_inv2ε
    have hd_le_log : (d : ℝ) ≤ Real.logb 2 (1 / (2 * ε)) := Nat.floor_le hlog_pos.le
    have hlog_lt_d1 : Real.logb 2 (1 / (2 * ε)) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2d_le : (2 : ℝ) ^ d ≤ 1 / (2 * ε) := by
      rw [← Real.rpow_natCast]
      exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hd_le_log
    have h2d_ε : (2 : ℝ) ^ d * ε ≤ 1 / 2 := by rw [le_div_iff₀ (by positivity)] at h2d_le; linarith
    have h2d_gt : 1 / (4 * ε) < (2 : ℝ) ^ d := by
      have hlt := (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp hlog_lt_d1
      have hrpow : (2 : ℝ) ^ ((d : ℝ) + 1) = 2 * (2 : ℝ) ^ d := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]; ring
      rw [hrpow, div_lt_iff₀ (by positivity)] at hlt
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hd1_le_log1 : (d : ℝ) + 1 ≤ Real.logb 2 (1 / ε) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
        Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
      rw [le_div_iff₀ (by positivity)] at h2d_le ⊢; linarith
    have hd_lt_k : d < k := by
      have : (d : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have h2d_le_2k : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hd_lt_k.le
    have hN_le : 2 * (2 * (2 ^ d - 1) + (k + 2)) ≤ n := by omega
    have hkn : k ≤ n := by omega
    have hdn : d ≤ n := hd_lt_k.le.trans hkn
    have hqn_half : ((k + 2 : ℕ) : ℝ) * (2 * (q : ℝ)) ^ (2 ^ d - 1) ≤
        (q : ℝ) ^ ((n : ℝ) / 2) := by
      have hexp_ge : ((2 * (2 ^ d - 1) + (k + 2) : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have hnR : ((2 * (2 * (2 ^ d - 1) + (k + 2)) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hN_le
        push_cast at hnR ⊢; linarith
      have hq2_ge : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
        have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        nlinarith
      have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ (k + 2) := by
        exact_mod_cast (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq2 (k + 2))
      calc ((k + 2 : ℕ) : ℝ) * (2 * (q : ℝ)) ^ (2 ^ d - 1)
          ≤ (q : ℝ) ^ (k + 2) * ((q : ℝ) ^ 2) ^ (2 ^ d - 1) :=
            mul_le_mul hk2_le (pow_le_pow_left₀ (by positivity) hq2_ge _)
              (by positivity) (by positivity)
        _ = (q : ℝ) ^ (2 * (2 ^ d - 1) + (k + 2)) := by rw [← pow_mul, ← pow_add, add_comm]
        _ ≤ (q : ℝ) ^ ((n : ℝ) / 2) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge
    have hlarge : (2 : ℝ) * (2 * (q : ℝ)) ^ (2 ^ d - 1) ≤ (q : ℝ) ^ ((n : ℝ) / 2) := by
      have h2le : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      exact (mul_le_mul_of_nonneg_right h2le (by positivity)).trans hqn_half
    obtain ⟨π, Ad, hπ_surj, hAd_fib, hAd_card⟩ :=
      iterated_popular_lines hScard d hdn h2d_ε hlarge
    have hAd_ge : k - d + 1 ≤ Ad.card := by
      have hexp_ge : (n : ℝ) / 2 ≤ (n : ℝ) * (1 - (2 : ℝ) ^ d * ε) := by
        have : 1 / 2 ≤ 1 - (2 : ℝ) ^ d * ε := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hprod_ge : ((k + 2 : ℕ) : ℝ) * (2 * (q : ℝ)) ^ (2 ^ d - 1) ≤
          (2 * (q : ℝ)) ^ (2 ^ d - 1) * (Ad.card : ℝ) :=
        (hqn_half.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge)).trans hAd_card
      have hpos : (0 : ℝ) < (2 * (q : ℝ)) ^ (2 ^ d - 1) := by positivity
      have hk2_le_card : ((k + 2 : ℕ) : ℝ) ≤ (Ad.card : ℝ) := by nlinarith
      have hnat : k + 2 ≤ Ad.card := by exact_mod_cast hk2_le_card
      omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hAd_ge
    obtain ⟨H', hH', hB_in_H'⟩ :=
      exists_isKFlat_superset_finset le_rfl (Nat.sub_le_sub_right hkn d) hB_card
    obtain ⟨H, hH, hpre⟩ := exists_preimage_isKFlat hd_lt_k.le hkn hπ_surj hH'
    have hbi_sub : B.biUnion (fun z ↦ S.filter (fun u ↦ π u = z)) ⊆ flatInter S H := by
      intro u hu
      obtain ⟨z, hzB, huS⟩ := Finset.mem_biUnion.mp hu
      exact mem_flatInter.mpr ⟨(Finset.mem_filter.mp huS).1,
        hpre u ((Finset.mem_filter.mp huS).2 ▸ hB_in_H' z hzB)⟩
    have hbi_disj : (B : Set (Fin (n - d) → F)).PairwiseDisjoint
        (fun z ↦ S.filter (fun u ↦ π u = z)) := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    have hcard_inter : (k - d + 1) * 2 ^ d ≤ (flatInter S H).card := by
      calc (k - d + 1) * 2 ^ d
          = B.card * 2 ^ d := by rw [hB_card]
        _ = ∑ _z ∈ B, 2 ^ d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ B, (S.filter (fun u ↦ π u = z)).card :=
            Finset.sum_le_sum fun z hz ↦ by convert hAd_fib z (hB_sub hz)
        _ = (B.biUnion (fun z ↦ S.filter (fun u ↦ π u = z))).card :=
            (Finset.card_biUnion hbi_disj).symm
        _ ≤ (flatInter S H).card := Finset.card_le_card hbi_sub
    have hstrict : ((k : ℝ) - Real.logb 2 (1 / ε)) / (8 * ε) <
        (((k - d + 1) * 2 ^ d : ℕ) : ℝ) := by
      have hk_diff : (k : ℝ) - Real.logb 2 (1 / ε) < ((k - d + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hd_lt_k.le, Nat.cast_one]; linarith
      have h8ε : 1 / (8 * ε) < ((2 ^ d : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact (div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)).trans h2d_gt
      calc ((k : ℝ) - Real.logb 2 (1 / ε)) / (8 * ε)
          = ((k : ℝ) - Real.logb 2 (1 / ε)) * (1 / (8 * ε)) := by ring
        _ < ((k - d + 1 : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) :=
            mul_lt_mul'' hk_diff h8ε hlog.le (by positivity)
        _ = (((k - d + 1) * 2 ^ d : ℕ) : ℝ) := by push_cast; rfl
    have hevH := (isSubspaceEvasive_iff.mp hev) H hH
    have hcard_R : (((k - d + 1) * 2 ^ d : ℕ) : ℝ) ≤ ((flatInter S H).card : ℝ) := by
      exact_mod_cast hcard_inter
    linarith

/-- **Remark after Sudakov–Tomon (full-flat boundary, `main.tex`, line 156)**: When
$c = |F|^k - 1$ (written $|F|^n - 1$ by a slip in `main.tex`), a subset $S \subseteq F^n$
fails to be $(k, |F|^k - 1)$-subspace evasive if and only if some $k$-flat $H \subseteq F^n$
meets $S$ in $|F|^k = c + 1$ points. -/
theorem not_isSubspaceEvasive_pow_sub_one_iff (F : Type*) [Field F] [Fintype F]
    (n k : ℕ) (S : Finset (Fin n → F)) :
    ¬ IsSubspaceEvasive F k ((Fintype.card F ^ k - 1 : ℕ) : ℝ) S ↔
      ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧
        (flatInter S H).card = Fintype.card F ^ k := by
  rw [isSubspaceEvasive_iff]
  push Not
  have hpos : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow k _ Fintype.card_pos
  constructor
  · rintro ⟨H, hH, hlt⟩
    have hlt_nat : Fintype.card F ^ k - 1 < (flatInter S H).card := by exact_mod_cast hlt
    have hle_univ : (flatInter S H).card ≤ Fintype.card F ^ k :=
      (Finset.card_le_card (flatInter_mono (Finset.subset_univ S) H)).trans_eq
        (card_flatInter_univ_of_isKFlat hH)
    exact ⟨H, hH, by omega⟩
  · rintro ⟨H, hH, hcard⟩
    exact ⟨H, hH, by exact_mod_cast (by omega : Fintype.card F ^ k - 1 < (flatInter S H).card)⟩

/-- **Remark after Sudakov–Tomon (non-implication of $[k, c + 1]$-flats, `main.tex`, line 156)**:
Whenever $k \le n$ and $c + 1 < |F|^k$, there exists a subset $S \subseteq F^n$ (namely
$S = F^n$) that is not $(k, c)$-subspace evasive yet satisfies $|S \cap H| \ne c + 1$ for
every $k$-flat $H$. -/
theorem exists_not_isSubspaceEvasive_and_no_flatInter_eq_succ (F : Type*) [Field F] [Fintype F]
    {n k c : ℕ} (hk : k ≤ n) (hc : c + 1 < Fintype.card F ^ k) :
    ∃ S : Finset (Fin n → F), ¬ IsSubspaceEvasive F k (c : ℝ) S ∧
      ∀ H : AffineSubspace F (Fin n → F), IsKFlat F k H → (flatInter S H).card ≠ c + 1 := by
  refine ⟨Finset.univ, ?_, fun H hH hcard ↦ ?_⟩
  · rw [isSubspaceEvasive_iff]
    push Not
    obtain ⟨H₀, hH₀⟩ := exists_isKFlat_of_le (F := F) hk
    refine ⟨H₀, hH₀, ?_⟩
    rw [card_flatInter_univ_of_isKFlat hH₀]
    exact_mod_cast (by omega : c < Fintype.card F ^ k)
  · rw [card_flatInter_univ_of_isKFlat hH] at hcard; omega

/-- **Remark after Sudakov–Tomon (threshold upper bound, `main.tex`, line 156)**: For every
$k \in \mathbb{N}$ and every $\varepsilon > 0$ (in particular $k \ge 1$ and
$\varepsilon \in (0, 0.05)$), we have
$\frac{k - \log_2(1 / \varepsilon)}{8 \varepsilon} < 2^{k - 3}$. -/
theorem sudakov_tomon_threshold_lt_two_pow_sub_three (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((k : ℝ) - Real.logb 2 (1 / ε)) / (8 * ε) < (2 : ℝ) ^ ((k : ℤ) - 3) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let y : ℝ := ε * (2 : ℝ) ^ k
  have hy : 0 < y := mul_pos hε h2k_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)] at h1; linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) h2
  have hexp_neg1_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hneg1_lt_loglog2 : (-1 : ℝ) < Real.log (Real.log 2) := by
    rw [← Real.log_exp (-1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (hexp_neg1_lt.trans hhalf_lt_log2)
  have hlogy_lt : Real.log y < y * Real.log 2 := by
    have hle := Real.log_le_sub_one_of_pos (mul_pos hy hlog2_pos)
    rw [Real.log_mul hy.ne' hlog2_pos.ne'] at hle; linarith
  have hnum_lt : (k : ℝ) - Real.logb 2 (1 / ε) < y := by
    have hlogb_eq : Real.logb 2 (1 / ε) = -Real.log ε / Real.log 2 := by
      rw [Real.logb, one_div, Real.log_inv]
    have hlogy_eq : Real.log y = Real.log ε + (k : ℝ) * Real.log 2 := by
      dsimp [y]; rw [Real.log_mul hε.ne' h2k_pos.ne', Real.log_pow]
    have hdiff_eq : (k : ℝ) - Real.logb 2 (1 / ε) = Real.log y / Real.log 2 := by
      rw [hlogb_eq, hlogy_eq]; field_simp; ring
    rw [hdiff_eq, div_lt_iff₀ hlog2_pos]; exact hlogy_lt
  have hrhs_eq : (2 : ℝ) ^ ((k : ℤ) - 3) = (2 : ℝ) ^ k / 8 := by
    have hmul : (2 : ℝ) ^ ((k : ℤ) - 3) * (2 : ℝ) ^ (3 : ℤ) = (2 : ℝ) ^ (k : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    rw [zpow_natCast] at hmul; norm_num at hmul; linarith
  rw [hrhs_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
  dsimp [y] at hnum_lt; linarith

end Papers.arxiv_2305_05632
