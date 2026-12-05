module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.PigeonHeight
public import Papers.arxiv_2302_13116.LowerBoundsBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous Element Matching Formulas (Section 5.3)

This module formalizes the $\mathrm{FO}_\Sigma[+]$ helper predicates and Lemma
`lem:Synchronous_element_matching` (`longversion.tex:4395`) of *"The $\mathsf{AC}^0$-Complexity
Of Visibly Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* `kindPred`, `deltaEqAt`, `pairDeltaEq`, `ltBlockCount`, `ratioEq`, `relativizePrefix`,
  `nuPlus`, `nuMinus`: $\mathrm{FO}_\Sigma[+]$ predicates encoding letter kinds, fixed-width
  height deltas, block-delta relativization of bounded-height languages, rational length ratios,
  and uniform step monotonicity.
* `synchronous_element_matching` (Lemma `lem:Synchronous_element_matching`,
  `longversion.tex:4395`): for a weakly length-synchronous VPL and a $\varphi_L(L)$-reachable
  $e \in O_L$ with $\mathcal{U}_e$ length-synchronous, construction of the $\mathrm{FO}_\Sigma[+]$
  4-ary predicate $\pi_e(x, x', y', y)$.

## Main definitions

* `ltBlockCount`, `ratioEq`, `kindPred`, `deltaEqAt`, `pairDeltaEq`, `relativizePrefix`,
  `nuPlus`, `nuMinus`

## Main results

* `synchronous_element_matching`: Lemma `lem:Synchronous_element_matching` (`longversion.tex:4395`)
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

/-! ### Arithmetic $\mathrm{FO}[+]$ helper predicates (`ltBlockCount`, `ratioEq`) -/

/-- Predicate `z < (y - y' + 1) / d` (when `d ∣ (y - y' + 1)` and `y' ≤ y`) in `FO[+]`:
`∃ t u, t = d * z + (d - 1) ∧ y' + t = u ∧ u ≤ y`. -/
def ltBlockCount {α : Type*} {m : ℕ} (d : ℕ) (y' y z : Fin m) : WordFOFormula α m :=
  .ex (.ex (and (mulAdd0 d (d - 1) z.castSucc.castSucc (Fin.last m).castSucc)
    (and (add0 y'.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m + 1)))
      (leOfAdd (Fin.last (m + 1)) y.castSucc.castSucc))))

theorem isFOPlus_ltBlockCount {α : Type*} {m : ℕ} (d : ℕ) (y' y z : Fin m) :
    (ltBlockCount (α := α) d y' y z).IsFOPlus :=
  isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
    (isFOPlus_and (isFOPlus_add0 _ _ _) (isFOPlus_leOfAdd _ _))

theorem realize_ltBlockCount {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {d L : ℕ} (hd : 0 < d) {y' y z : Fin m} {v : Fin m → Fin ℓ}
    (hyy : (v y').val ≤ (v y).val) (hL : (v y).val - (v y').val + 1 = L * d) :
    (ltBlockCount (α := α) d y' y z).Realize w M v ↔ (v z).val < L := by
  simp only [ltBlockCount, Realize, realize_and, realize_mulAdd0, realize_add0, realize_leOfAdd,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨t, u, ht, hu, hle⟩
    have hmul : ((v z).val + 1) * d ≤ L * d := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
    have := Nat.le_of_mul_le_mul_right hmul hd
    omega
  · intro hlt
    have hmul : d * (v z).val + (d - 1) ≤ (v y).val - (v y').val := by
      have h1 : ((v z).val + 1) * d ≤ L * d := Nat.mul_le_mul_right d hlt
      rw [Nat.add_mul, one_mul, Nat.mul_comm] at h1; omega
    have hy_lt := (v y).isLt
    exact ⟨⟨d * (v z).val + (d - 1), by omega⟩, ⟨(v y').val + (d * (v z).val + (d - 1)), by omega⟩,
      rfl, rfl, by dsimp only; omega⟩

/-- Ratio predicate `(x' - x + 1) * d = (y - y' + 1) * n` (for coprime `n, d > 0` and
`x ≤ x'`, `y' ≤ y`) in `FO[+]`: `∃ q t1 t2, t1 = n*q + (n-1) ∧ x + t1 = x' ∧
t2 = d*q + (d-1) ∧ y' + t2 = y`. -/
def ratioEq {α : Type*} {m : ℕ} (n d : ℕ) (x x' y' y : Fin m) : WordFOFormula α m :=
  .ex (.ex (.ex
    (and (mulAdd0 n (n - 1) (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc)
    (and (add0 x.castSucc.castSucc.castSucc (Fin.last (m + 1)).castSucc
        x'.castSucc.castSucc.castSucc)
    (and (mulAdd0 d (d - 1) (Fin.last m).castSucc.castSucc (Fin.last (m + 2)))
         (add0 y'.castSucc.castSucc.castSucc (Fin.last (m + 2))
           y.castSucc.castSucc.castSucc))))))

theorem isFOPlus_ratioEq {α : Type*} {m : ℕ} (n d : ℕ) (x x' y' y : Fin m) :
    (ratioEq (α := α) n d x x' y' y).IsFOPlus :=
  isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
    (isFOPlus_and (isFOPlus_add0 _ _ _)
      (isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _) (isFOPlus_add0 _ _ _)))

theorem realize_ratioEq {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hcop : Nat.Coprime n d)
    {x x' y' y : Fin m} {v : Fin m → Fin ℓ}
    (hxx : (v x).val ≤ (v x').val) (hyy : (v y').val ≤ (v y).val) :
    (ratioEq (α := α) n d x x' y' y).Realize w M v ↔
      ((v x').val - (v x).val + 1) * d = ((v y).val - (v y').val + 1) * n := by
  simp only [ratioEq, Realize, realize_and, realize_mulAdd0, realize_add0, Fin.snoc_last,
    Fin.snoc_castSucc]
  constructor
  · rintro ⟨q, t1, t2, ht1, hx', ht2, hy⟩
    have h1 : (v x').val - (v x).val + 1 = (q.val + 1) * n := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
    have h2 : (v y).val - (v y').val + 1 = (q.val + 1) * d := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
    rw [h1, h2]; ring
  · intro heq
    have hndvd : n ∣ ((v x').val - (v x).val + 1) :=
      hcop.dvd_of_dvd_mul_right ⟨(v y).val - (v y').val + 1, by linarith⟩
    obtain ⟨L, hL⟩ := hndvd
    have hLpos : 0 < L := by
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · simp at hL
      · exact hpos
    have hLd : (v y).val - (v y').val + 1 = L * d := by
      have : n * (L * d) = n * ((v y).val - (v y').val + 1) := by
        calc n * (L * d) = (n * L) * d := by ring
          _ = ((v x').val - (v x).val + 1) * d := by rw [← hL]
          _ = ((v y).val - (v y').val + 1) * n := heq
          _ = n * ((v y).val - (v y').val + 1) := Nat.mul_comm _ _
      exact (Nat.eq_of_mul_eq_mul_left hn this).symm
    have hx'_lt := (v x').isLt
    have hy_lt := (v y).isLt
    have hq_lt : L - 1 < ℓ := by
      have : L ≤ n * L := Nat.le_mul_of_pos_left L hn
      omega
    have ht1_lt : n * (L - 1) + (n - 1) < ℓ := by
      have : n * (L - 1) + n = n * L := by
        cases L with | zero => omega | succ L' => simp [Nat.mul_succ]
      omega
    have ht2_lt : d * (L - 1) + (d - 1) < ℓ := by
      have : d * (L - 1) + d = L * d := by
        cases L with | zero => omega | succ L' => rw [Nat.succ_mul, Nat.mul_comm]; simp
      omega
    refine ⟨⟨L - 1, hq_lt⟩, ⟨n * (L - 1) + (n - 1), ht1_lt⟩, ⟨d * (L - 1) + (d - 1), ht2_lt⟩,
      rfl, ?_, rfl, ?_⟩
    · dsimp only
      have : n * (L - 1) + n = n * L := by
        cases L with | zero => omega | succ L' => simp [Nat.mul_succ]
      omega
    · dsimp only
      have : d * (L - 1) + d = L * d := by
        cases L with | zero => omega | succ L' => rw [Nat.succ_mul, Nat.mul_comm]; simp
      omega

/-! ### Helper $\mathrm{FO}_\Sigma[+]$ formulas (`longversion.tex:4808–5033`) -/

/-- Height delta of a `LetterKind`. -/
private def kindDelta : LetterKind → ℤ
  | .call => 1
  | .int => 0
  | .ret => -1

private theorem kindDelta_eq_letterDelta {α : Type*} (V : VPAlphabet α) (a : α) :
    kindDelta (V.kind a) = V.letterDelta a := rfl

private instance : Fintype LetterKind where
  elems := {.call, .int, .ret}
  complete x := by cases x <;> simp

section HelperFormulas

variable {α : Type*} [Fintype α] (V : VPAlphabet α)

/-- Letter-kind predicate (`V.kind w[x] = k`) as a finite disjunction of `.letter` atoms. -/
noncomputable def kindPred {m : ℕ} (k : LetterKind) (x : Fin m) : WordFOFormula α m :=
  listOr ((Finset.univ.filter fun a : α => V.kind a = k).toList.map fun a => .letter a x)

theorem isFOPlus_kindPred {m : ℕ} (k : LetterKind) (x : Fin m) :
    (kindPred V k x).IsFOPlus := by
  apply isFOPlus_listOr
  intro φ hφ
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
  trivial

@[simp]
theorem realize_kindPred {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {k : LetterKind} {x : Fin m} {v : Fin m → Fin ℓ} :
    (kindPred V k x).Realize w M v ↔ V.kind (w (v x)) = k := by
  simp only [kindPred, realize_listOr, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, hka, rfl⟩, hwa⟩
    change w (v x) = a at hwa
    rw [hwa]; exact hka
  · intro hk
    exact ⟨.letter (w (v x)) x, ⟨w (v x), hk, rfl⟩, rfl⟩

/-- Formula $H_k^h(x)$ (`longversion.tex:4810`): the length-`k` block starting at `x` has
height delta `h`. -/
noncomputable def deltaEqAt {m : ℕ} (k : ℕ) (h : ℤ) (x : Fin m) : WordFOFormula α m :=
  listOr <|
    ((Finset.univ.filter fun f : Fin k → LetterKind =>
      (∑ p : Fin k, kindDelta (f p)) = h).toList).map fun f =>
        listAnd <| (List.finRange k).map fun p =>
          .ex (and (addConst0 p.val x.castSucc (Fin.last m)) (kindPred V (f p) (Fin.last m)))

theorem isFOPlus_deltaEqAt {m : ℕ} (k : ℕ) (h : ℤ) (x : Fin m) :
    (deltaEqAt V k h x).IsFOPlus := by
  apply isFOPlus_listOr
  intro φ hφ
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hφ
  apply isFOPlus_listAnd
  intro ψ hψ
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
  exact isFOPlus_and (isFOPlus_addConst0 p.val _ _) (isFOPlus_kindPred V _ _)

theorem realize_deltaEqAt {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {k : ℕ} {h : ℤ} {x : Fin m} {v : Fin m → Fin ℓ} (hfit : (v x).val + k ≤ ℓ) :
    (deltaEqAt V k h x).Realize w M v ↔
      heightDelta V (((List.ofFn w).drop (v x).val).take k) = h := by
  have hsum_eq : heightDelta V (((List.ofFn w).drop (v x).val).take k) =
      ∑ p : Fin k, kindDelta (V.kind (w ⟨(v x).val + p.val, by omega⟩)) := by
    have hlist : ((List.ofFn w).drop (v x).val).take k =
        List.ofFn (fun p : Fin k => w ⟨(v x).val + p.val, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => by
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [hlist]
    have hgen : ∀ (n : ℕ) (g : Fin n → α),
        heightDelta V (List.ofFn g) = ∑ p : Fin n, kindDelta (V.kind (g p)) := by
      intro n
      induction n with
      | zero => intro _; simp [List.ofFn_zero]
      | succ n ih =>
        intro g
        rw [List.ofFn_succ, heightDelta_cons, ih, Fin.sum_univ_succ, kindDelta_eq_letterDelta]
    exact hgen k _
  simp only [deltaEqAt, realize_listOr, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨f, hfsum, rfl⟩, hconj⟩
    rw [realize_listAnd] at hconj
    rw [hsum_eq, ← hfsum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := hconj _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
    simp only [Realize, realize_and, realize_addConst0, realize_kindPred, Fin.snoc_last,
      Fin.snoc_castSucc] at hp
    obtain ⟨idx, hidx, hk⟩ := hp
    have heq : idx = ⟨(v x).val + p.val, by omega⟩ := Fin.ext hidx
    rw [← heq, hk]
  · intro hdel
    let f : Fin k → LetterKind := fun p => V.kind (w ⟨(v x).val + p.val, by omega⟩)
    refine ⟨_, ⟨f, hsum_eq.symm.trans hdel, rfl⟩, ?_⟩
    rw [realize_listAnd]
    intro ψ hψ
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
    simp only [Realize, realize_and, realize_addConst0, realize_kindPred, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact ⟨⟨(v x).val + p.val, by omega⟩, rfl, rfl⟩

/-- Formula $D^h_{n, d}(x, y, z)$ (`longversion.tex:4828`): for 0-indexed block index `z`, the
concatenation of the `z`-th left block of length `n` starting from `x` and `z`-th right block of
length `d` going left from `y` has height delta `h`. -/
noncomputable def pairDeltaEq {m : ℕ} (n d : ℕ) (h : ℤ) (x y z : Fin m) : WordFOFormula α m :=
  listOr <|
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)).toList.filter fun h1 =>
        -(d : ℤ) ≤ h - h1 ∧ h - h1 ≤ (d : ℤ)).map fun h1 =>
      and
        (.ex (.ex (and (mulAdd0 n 0 z.castSucc.castSucc (Fin.last m).castSucc)
          (and (add0 x.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m + 1)))
            (deltaEqAt V n h1 (Fin.last (m + 1)))))))
        (.ex (.ex (and (mulAdd0 d (d - 1) z.castSucc.castSucc (Fin.last m).castSucc)
          (and (add0 (Fin.last (m + 1)) (Fin.last m).castSucc y.castSucc.castSucc)
            (deltaEqAt V d (h - h1) (Fin.last (m + 1)))))))

theorem isFOPlus_pairDeltaEq {m : ℕ} (n d : ℕ) (h : ℤ) (x y z : Fin m) :
    (pairDeltaEq V n d h x y z).IsFOPlus := by
  apply isFOPlus_listOr
  intro φ hφ
  obtain ⟨h1, _, rfl⟩ := List.mem_map.mp hφ
  exact isFOPlus_and
    (isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
      (isFOPlus_and (isFOPlus_add0 _ _ _) (isFOPlus_deltaEqAt V _ _ _)))
    (isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
      (isFOPlus_and (isFOPlus_add0 _ _ _) (isFOPlus_deltaEqAt V _ _ _)))

theorem realize_pairDeltaEq {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {h : ℤ} {x y z : Fin m} {v : Fin m → Fin ℓ}
    (hfitL : (v x).val + ((v z).val + 1) * n ≤ ℓ)
    (hfitR : ((v z).val + 1) * d ≤ (v y).val + 1) :
    (pairDeltaEq V n d h x y z).Realize w M v ↔
      heightDelta V (((List.ofFn w).drop ((v x).val + (v z).val * n)).take n) +
        heightDelta V (((List.ofFn w).drop ((v y).val + 1 - ((v z).val + 1) * d)).take d) = h := by
  let lsVal : ℕ := (v x).val + (v z).val * n
  let rsVal : ℕ := (v y).val + 1 - ((v z).val + 1) * d
  have hls_fit : lsVal + n ≤ ℓ := by
    dsimp only [lsVal]; rw [Nat.add_mul, one_mul] at hfitL; omega
  have hrs_fit : rsVal + d ≤ ℓ := by
    have := (v y).isLt
    dsimp only [rsVal]; rw [Nat.add_mul, one_mul] at hfitR ⊢; omega
  simp only [pairDeltaEq, realize_listOr, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_Icc, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨h1, ⟨⟨_, _⟩, _, _⟩, rfl⟩, hBoth⟩
    rw [realize_and] at hBoth
    obtain ⟨hL, hR⟩ := hBoth
    simp only [Realize, realize_and, realize_mulAdd0, realize_add0, Fin.snoc_last,
      Fin.snoc_castSucc] at hL hR
    obtain ⟨t1, ls, ht1, hls_eq, hdelL⟩ := hL
    obtain ⟨t2, rs, ht2, hrs_eq, hdelR⟩ := hR
    have hls_val : ls.val = lsVal := by
      dsimp only [lsVal]; rw [← hls_eq, ← ht1, add_zero, Nat.mul_comm]
    have hrs_val : rs.val = rsVal := by
      dsimp only [rsVal]; rw [← ht2] at hrs_eq
      rw [Nat.add_mul, one_mul, Nat.mul_comm] at hfitR ⊢; omega
    rw [realize_deltaEqAt V (by simpa [Fin.snoc_last, hls_val] using hls_fit)] at hdelL
    rw [realize_deltaEqAt V (by simpa [Fin.snoc_last, hrs_val] using hrs_fit)] at hdelR
    simp only [Fin.snoc_last] at hdelL hdelR
    rw [hls_val] at hdelL; rw [hrs_val] at hdelR
    dsimp only [lsVal, rsVal] at hdelL hdelR
    omega
  · intro hsum
    let h1 := heightDelta V (((List.ofFn w).drop lsVal).take n)
    let h2 := heightDelta V (((List.ofFn w).drop rsVal).take d)
    have hh1_le : -(n : ℤ) ≤ h1 ∧ h1 ≤ (n : ℤ) := by
      have hlen : (((List.ofFn w).drop lsVal).take n).length ≤ n := List.length_take_le _ _
      have ha := neg_length_le_heightDelta V (((List.ofFn w).drop lsVal).take n)
      have hb := heightDelta_le_length V (((List.ofFn w).drop lsVal).take n)
      omega
    have hh2_le : -(d : ℤ) ≤ h2 ∧ h2 ≤ (d : ℤ) := by
      have hlen : (((List.ofFn w).drop rsVal).take d).length ≤ d := List.length_take_le _ _
      have ha := neg_length_le_heightDelta V (((List.ofFn w).drop rsVal).take d)
      have hb := heightDelta_le_length V (((List.ofFn w).drop rsVal).take d)
      omega
    have hh2_eq : h - h1 = h2 := by dsimp only [h1, h2, lsVal, rsVal]; omega
    refine ⟨_, ⟨h1, ⟨hh1_le, by rw [hh2_eq]; exact hh2_le⟩, rfl⟩, ?_⟩
    rw [realize_and]
    refine ⟨?_, ?_⟩
    · simp only [Realize, realize_and, realize_mulAdd0, realize_add0, Fin.snoc_last,
        Fin.snoc_castSucc]
      have ht1_lt : n * (v z).val < ℓ := by
        rw [Nat.add_mul, one_mul] at hfitL
        have : n * (v z).val = (v z).val * n := Nat.mul_comm _ _
        omega
      refine ⟨⟨n * (v z).val, ht1_lt⟩, ⟨lsVal, by omega⟩, by simp,
        by dsimp only [lsVal]; rw [Nat.mul_comm], ?_⟩
      rw [realize_deltaEqAt V (by simpa using hls_fit)]
      simp only [Fin.snoc_last]; rfl
    · simp only [Realize, realize_and, realize_mulAdd0, realize_add0, Fin.snoc_last,
        Fin.snoc_castSucc]
      have ht2_lt : d * (v z).val + (d - 1) < ℓ := by
        have := (v y).isLt
        rw [Nat.add_mul, one_mul, Nat.mul_comm] at hfitR; omega
      refine ⟨⟨d * (v z).val + (d - 1), ht2_lt⟩, ⟨rsVal, by omega⟩, rfl,
        by dsimp only [rsVal]; rw [Nat.add_mul, one_mul, Nat.mul_comm] at hfitR ⊢; omega, ?_⟩
      rw [realize_deltaEqAt V (by simpa using hrs_fit)]
      simp only [Fin.snoc_last]; exact hh2_eq.symm

/-- Relativize an `IsFOPlus` formula over `Fin (2 * (n + d) + 1)` with `m` free variables onto
the length-`L` block-delta word inside `(x, x', y', y)` (variables `0, 1, 2, 3`, followed by
the `m` relativized variables `4, ..., m + 3`). -/
noncomputable def relativizePrefix (n d : ℕ) :
    {m : ℕ} → WordFOFormula (Fin (2 * (n + d) + 1)) m → WordFOFormula α (4 + m)
  | _, .letter a z =>
      pairDeltaEq V n d (deltaP (n + d) a)
        ⟨0, by omega⟩ ⟨3, by omega⟩ (Fin.natAdd 4 z)
  | _, .add a b c => .add (Fin.natAdd 4 a) (Fin.natAdd 4 b) (Fin.natAdd 4 c)
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (relativizePrefix n d φ) (relativizePrefix n d ψ)
  | m, .ex φ =>
      .ex (and
        (ltBlockCount d ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.last (4 + m)))
        (relativizePrefix n d φ))
  | _, _ => .falsum

theorem isFOPlus_relativizePrefix (n d : ℕ) {m : ℕ}
    (φ : WordFOFormula (Fin (2 * (n + d) + 1)) m) (hφ : φ.IsFOPlus) :
    (relativizePrefix V n d φ).IsFOPlus := by
  induction φ with
  | letter a z => exact isFOPlus_pairDeltaEq V n d _ _ _ _
  | add _ _ _ => trivial
  | falsum => trivial
  | imp _ _ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | ex _ ih => exact isFOPlus_and (isFOPlus_ltBlockCount d _ _ _) (ih hφ)
  | lt _ _ | modPred _ _ _ | matchRel _ _ | numPred _ _ => exact False.elim hφ

private theorem realize_relativizePrefix {ℓ : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {n d L : ℕ} (hn : 0 < n) (hd : 0 < d) {i i' j' j : Fin ℓ}
    (hii' : i.val ≤ i'.val) (hjj' : j'.val ≤ j.val)
    (hLn : i'.val - i.val + 1 = L * n) (hLd : j.val - j'.val + 1 = L * d)
    (hLle : L ≤ ℓ)
    (wtilde : Fin L → Fin (2 * (n + d) + 1))
    (hwtilde : ∀ z : Fin L, deltaP (n + d) (wtilde z) =
      heightDelta V (((List.ofFn w).drop (i.val + z.val * n)).take n) +
      heightDelta V (((List.ofFn w).drop (j.val + 1 - (z.val + 1) * d)).take d))
    {m : ℕ} (φ : WordFOFormula (Fin (2 * (n + d) + 1)) m) (hφ : φ.IsFOPlus)
    (u : Fin m → Fin L) :
    (relativizePrefix V n d φ).Realize w M
        (Fin.append ![i, i', j', j] (fun k => ⟨(u k).val, by omega⟩)) ↔
      φ.Realize wtilde (fun _ _ => False) u := by
  induction φ with
  | letter a z =>
    set v : Fin (4 + _) → Fin ℓ := Fin.append ![i, i', j', j] (fun k => ⟨(u k).val, by omega⟩)
    have hv0 : v ⟨0, by omega⟩ = i := rfl
    have hv3 : v ⟨3, by omega⟩ = j := rfl
    have hvz : (v (Fin.natAdd 4 z)).val = (u z).val := by
      dsimp only [v]; rw [Fin.append_right]
    have hfitL : (v ⟨0, by omega⟩).val + ((v (Fin.natAdd 4 z)).val + 1) * n ≤ ℓ := by
      rw [hv0, hvz]
      have h1 : ((u z).val + 1) * n ≤ L * n := Nat.mul_le_mul_right n (u z).isLt
      have := i'.isLt; omega
    have hfitR : ((v (Fin.natAdd 4 z)).val + 1) * d ≤ (v ⟨3, by omega⟩).val + 1 := by
      rw [hv3, hvz]
      have h1 : ((u z).val + 1) * d ≤ L * d := Nat.mul_le_mul_right d (u z).isLt
      omega
    dsimp only [relativizePrefix]
    rw [realize_pairDeltaEq V hn hd hfitL hfitR, hv0, hv3, hvz, ← hwtilde (u z)]
    change deltaP (n + d) (wtilde (u z)) = deltaP (n + d) a ↔ wtilde (u z) = a
    simp only [deltaP_eq, Fin.ext_iff]
    omega
  | add a b c =>
    set v : Fin (4 + _) → Fin ℓ := Fin.append ![i, i', j', j] (fun k => ⟨(u k).val, by omega⟩)
    change (v (Fin.natAdd 4 a)).val + (v (Fin.natAdd 4 b)).val + 1 = (v (Fin.natAdd 4 c)).val ↔
      (u a).val + (u b).val + 1 = (u c).val
    simp only [v, Fin.append_right]
  | falsum => rfl
  | imp φ₁ φ₂ ih1 ih2 =>
    change ((relativizePrefix V n d φ₁).Realize w M _ →
        (relativizePrefix V n d φ₂).Realize w M _) ↔
      (φ₁.Realize wtilde (fun _ _ => False) u → φ₂.Realize wtilde (fun _ _ => False) u)
    rw [ih1 hφ.1 u, ih2 hφ.2 u]
  | @ex m' φ ih =>
    set v : Fin (4 + m') → Fin ℓ := Fin.append ![i, i', j', j] (fun k => ⟨(u k).val, by omega⟩)
    simp only [relativizePrefix, Realize, realize_and]
    have hsnoc_eq : ∀ (k : Fin L),
        Fin.snoc v ⟨k.val, by omega⟩ =
          Fin.append ![i, i', j', j]
            (fun t : Fin (m' + 1) =>
              ⟨((Fin.snoc u k : Fin (m' + 1) → Fin L) t).val, by omega⟩) := by
      intro k
      funext idx
      refine Fin.lastCases ?_ ?_ idx
      · rw [Fin.snoc_last]
        have hlast : (Fin.last (4 + m') : Fin (4 + (m' + 1))) = Fin.natAdd 4 (Fin.last m') :=
          Fin.ext (by simp)
        change (⟨k.val, _⟩ : Fin ℓ) =
          Fin.append ![i, i', j', j]
            (fun t : Fin (m' + 1) =>
              ⟨((Fin.snoc u k : Fin (m' + 1) → Fin L) t).val, by omega⟩)
            (Fin.last (4 + m'))
        rw [hlast, Fin.append_right]
        exact Fin.ext (by simp)
      · intro idx'
        rw [Fin.snoc_castSucc]
        refine Fin.addCases ?_ ?_ idx'
        · intro a
          have h1 : (Fin.castAdd m' a).castSucc = Fin.castAdd (m' + 1) a := Fin.ext (by simp)
          dsimp only [v]
          rw [h1, Fin.append_left, Fin.append_left]
        · intro b
          have h1 : (Fin.natAdd 4 b).castSucc = Fin.natAdd 4 b.castSucc := Fin.ext (by simp)
          dsimp only [v]
          rw [h1, Fin.append_right, Fin.append_right]
          exact Fin.ext (by simp)
    have hsnoc_y' : ∀ x : Fin ℓ,
        (Fin.snoc (α := fun _ => Fin ℓ) v x ⟨2, by omega⟩).val = j'.val :=
      fun x => by
        have h2 : (⟨2, by omega⟩ : Fin (4 + m' + 1)) =
            (Fin.castAdd m' (⟨2, by omega⟩ : Fin 4)).castSucc := Fin.ext rfl
        rw [h2, Fin.snoc_castSucc]; dsimp only [v]; rw [Fin.append_left]; rfl
    have hsnoc_y : ∀ x : Fin ℓ,
        (Fin.snoc (α := fun _ => Fin ℓ) v x ⟨3, by omega⟩).val = j.val :=
      fun x => by
        have h3 : (⟨3, by omega⟩ : Fin (4 + m' + 1)) =
            (Fin.castAdd m' (⟨3, by omega⟩ : Fin 4)).castSucc := Fin.ext rfl
        rw [h3, Fin.snoc_castSucc]; dsimp only [v]; rw [Fin.append_left]; rfl
    constructor
    · rintro ⟨idx, hlt, hbody⟩
      have hidx_lt : idx.val < L := by
        have h2 := (realize_ltBlockCount (α := α) hd (L := L)
          (v := Fin.snoc v idx) (y' := ⟨2, by omega⟩) (y := ⟨3, by omega⟩)
          (z := Fin.last (4 + m'))
          (by rw [hsnoc_y', hsnoc_y]; exact hjj')
          (by rw [hsnoc_y', hsnoc_y]; exact hLd)).mp hlt
        simpa using h2
      let k : Fin L := ⟨idx.val, hidx_lt⟩
      refine ⟨k, (ih hφ (Fin.snoc u k)).mp ?_⟩
      have hidx_eq : idx = ⟨k.val, by omega⟩ := Fin.ext rfl
      rw [hidx_eq, hsnoc_eq k] at hbody
      exact hbody
    · rintro ⟨k, hbody⟩
      refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
      · exact (realize_ltBlockCount (α := α) hd (L := L)
          (v := Fin.snoc v ⟨k.val, by omega⟩) (y' := ⟨2, by omega⟩) (y := ⟨3, by omega⟩)
          (z := Fin.last (4 + m'))
          (by rw [hsnoc_y', hsnoc_y]; exact hjj')
          (by rw [hsnoc_y', hsnoc_y]; exact hLd)).mpr (by rw [Fin.snoc_last]; exact k.isLt)
      · rw [hsnoc_eq k]
        exact (ih hφ (Fin.snoc u k)).mpr hbody
  | lt _ _ | modPred _ _ _ | matchRel _ _ | numPred _ _ => exact False.elim hφ

/-- Formula $\nu_l^+(x, x')$ (`longversion.tex:4987`): every length-`l` block in `[x, x']` has
`Δ ≥ 1`, and every prefix of `[x, x']` has `Δ ≥ 0`. -/
noncomputable def nuPlus {m : ℕ} (l : ℕ) (x x' : Fin m) : WordFOFormula α m :=
  and
    (listAnd <| (List.range (l * l)).map fun k0 =>
      .imp (.ex (and (addConst0 k0 x.castSucc (Fin.last m))
          (leOfAdd (Fin.last m) x'.castSucc)))
        (listOr <| (List.range (k0 + 2)).map fun h : ℕ => deltaEqAt V (k0 + 1) (h : ℤ) x))
    (all <| .imp
      (.ex (.ex (and (mulAdd0 l (l - 1) (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc)
        (and (add0 x.castSucc.castSucc.castSucc (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
          (leOfAdd (Fin.last (m + 2)) x'.castSucc.castSucc.castSucc)))))
      (.ex (.ex (and (mulAdd0 l 0 (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc)
        (and (add0 x.castSucc.castSucc.castSucc (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
          (listOr <| (List.range l).map fun h0 : ℕ =>
            deltaEqAt V l ((h0 + 1 : ℕ) : ℤ) (Fin.last (m + 2))))))))

theorem isFOPlus_nuPlus {m : ℕ} (l : ℕ) (x x' : Fin m) : (nuPlus V l x x').IsFOPlus := by
  refine isFOPlus_and (isFOPlus_listAnd ?_) (isFOPlus_all ⟨?_, ?_⟩)
  · intro φ hφ
    obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hφ
    refine ⟨isFOPlus_and (isFOPlus_addConst0 _ _ _) (isFOPlus_leOfAdd _ _), isFOPlus_listOr ?_⟩
    intro ψ hψ; obtain ⟨h, _, rfl⟩ := List.mem_map.mp hψ
    exact isFOPlus_deltaEqAt V _ _ _
  · exact isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
      (isFOPlus_and (isFOPlus_add0 _ _ _) (isFOPlus_leOfAdd _ _))
  · refine isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
      (isFOPlus_and (isFOPlus_add0 _ _ _) (isFOPlus_listOr ?_))
    intro ψ hψ; obtain ⟨h0, _, rfl⟩ := List.mem_map.mp hψ
    exact isFOPlus_deltaEqAt V _ _ _

theorem realize_nuPlus {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {l : ℕ} (hl : 0 < l) {x x' : Fin m} {v : Fin m → Fin ℓ}
    (hxx : (v x).val ≤ (v x').val) :
    (nuPlus V l x x').Realize w M v ↔
      (∀ q : ℕ, 0 < q → q * l ≤ (v x').val - (v x).val + 1 →
        1 ≤ heightDelta V (((List.ofFn w).drop ((v x).val + (q - 1) * l)).take l)) ∧
      (∀ p : ℕ, 1 ≤ p → p ≤ (v x').val - (v x).val + 1 →
        0 ≤ heightDelta V (((List.ofFn w).drop (v x).val).take p)) := by
  have hx'_lt := (v x').isLt
  simp only [nuPlus, realize_and, realize_listAnd, realize_all, Realize]
  constructor
  · rintro ⟨hsmall, hblocks⟩
    have hblk : ∀ q : ℕ, 0 < q → q * l ≤ (v x').val - (v x).val + 1 →
        1 ≤ heightDelta V (((List.ofFn w).drop ((v x).val + (q - 1) * l)).take l) := by
      intro q hq hql
      have hq1_lt : q - 1 < ℓ := by
        have : q ≤ q * l := Nat.le_mul_of_pos_right q hl
        omega
      have hspec := hblocks ⟨q - 1, hq1_lt⟩
      have hpre : ∃ t u : Fin ℓ,
          l * (q - 1) + (l - 1) = t.val ∧ (v x).val + t.val = u.val ∧ u.val ≤ (v x').val := by
        have hlt_t : l * (q - 1) + (l - 1) < ℓ := by
          have : l * (q - 1) + l = q * l := by
            cases q with | zero => omega | succ q' => rw [Nat.succ_mul, Nat.mul_comm]; simp
          omega
        have hle_u : (v x).val + (l * (q - 1) + (l - 1)) ≤ (v x').val := by
          have : l * (q - 1) + l = q * l := by
            cases q with | zero => omega | succ q' => rw [Nat.succ_mul, Nat.mul_comm]; simp
          omega
        exact ⟨⟨l * (q - 1) + (l - 1), hlt_t⟩,
          ⟨(v x).val + (l * (q - 1) + (l - 1)), by omega⟩, rfl, rfl, hle_u⟩
      have hres := hspec (by
        simp only [realize_mulAdd0, realize_add0, realize_leOfAdd, Fin.snoc_last,
          Fin.snoc_castSucc]
        exact hpre)
      simp only [realize_mulAdd0, realize_add0, realize_listOr, List.mem_map, List.mem_range,
        Fin.snoc_last, Fin.snoc_castSucc] at hres
      obtain ⟨s, st, hs, hst, _, ⟨h0, _, rfl⟩, hdel⟩ := hres
      have hst_val : st.val = (v x).val + (q - 1) * l := by
        rw [← hst, ← hs, add_zero, Nat.mul_comm]
      have hfit : st.val + l ≤ ℓ := by
        rw [hst_val]
        have : (q - 1) * l + l = q * l := by
          cases q with | zero => omega | succ q' => simp [Nat.succ_mul]
        omega
      rw [realize_deltaEqAt V (by simpa [Fin.snoc_last] using hfit)] at hdel
      simp only [Fin.snoc_last] at hdel
      rw [hst_val] at hdel
      omega
    refine ⟨hblk, fun p hp1 hple => ?_⟩
    by_cases hp_sm : p ≤ l * l
    · have hmem := hsmall _ (List.mem_map.mpr ⟨p - 1, List.mem_range.mpr (by omega), rfl⟩)
      simp only [Realize, realize_and, realize_addConst0, realize_leOfAdd, realize_listOr,
        List.mem_map, List.mem_range, Fin.snoc_last, Fin.snoc_castSucc] at hmem
      have hpre : ∃ u : Fin ℓ, u.val = (v x).val + (p - 1) ∧ u.val ≤ (v x').val :=
        ⟨⟨(v x).val + (p - 1), by omega⟩, rfl, by dsimp only; omega⟩
      obtain ⟨_, ⟨h, _, rfl⟩, hdel⟩ := hmem hpre
      rw [realize_deltaEqAt V (by omega)] at hdel
      rw [show p - 1 + 1 = p by omega] at hdel
      omega
    · let q := p / l
      let r := p % l
      have hp_eq : p = q * l + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod p l).symm
      have hr_lt : r < l := Nat.mod_lt p hl
      have hq_ge : l ≤ q := by
        by_contra hlt; have : q + 1 ≤ l := by omega
        have : q * l + r < l * l := by nlinarith
        omega
      have hsplit : ((List.ofFn w).drop (v x).val).take p =
          ((List.ofFn w).drop (v x).val).take (q * l) ++
            ((List.ofFn w).drop ((v x).val + q * l)).take r := by
        refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take, List.length_drop, List.length_ofFn] at ht₁
        rw [List.getElem_take, List.getElem_drop]
        by_cases hlt : t < q * l
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
          simp only [List.length_take, List.length_drop, List.length_ofFn]
          congr 1; omega
      have hblks_sum : ∀ m' : ℕ, m' * l ≤ (v x').val - (v x).val + 1 →
          (m' : ℤ) ≤ heightDelta V (((List.ofFn w).drop (v x).val).take (m' * l)) := by
        intro m'
        induction m' with
        | zero => intro _; simp
        | succ m' ihm =>
          intro hmle
          have hsp : ((List.ofFn w).drop (v x).val).take ((m' + 1) * l) =
              ((List.ofFn w).drop (v x).val).take (m' * l) ++
                ((List.ofFn w).drop ((v x).val + m' * l)).take l := by
            refine List.ext_getElem
              (by
                simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_append]
                rw [Nat.succ_mul]; omega) fun t ht₁ ht₂ => ?_
            simp only [List.length_take, List.length_drop, List.length_ofFn] at ht₁
            rw [List.getElem_take, List.getElem_drop]
            by_cases hlt : t < m' * l
            · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
            · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
              simp only [List.length_take, List.length_drop, List.length_ofFn]
              congr 1; omega
          rw [hsp, heightDelta_append]
          have h1 := ihm (by rw [Nat.succ_mul] at hmle; omega)
          have h2 := hblk (m' + 1) (Nat.succ_pos m') hmle
          simp only [Nat.add_sub_cancel] at h2
          push_cast; omega
      rw [hsplit, heightDelta_append]
      have h1 := hblks_sum q (by omega)
      have h2 := neg_length_le_heightDelta V (((List.ofFn w).drop ((v x).val + q * l)).take r)
      have hlen_r : (((List.ofFn w).drop ((v x).val + q * l)).take r).length ≤ r :=
        List.length_take_le _ _
      omega
  · rintro ⟨hblk, hpref⟩
    constructor
    · intro φ hφ
      obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hφ
      simp only [Realize, realize_and, realize_addConst0, realize_leOfAdd, realize_listOr,
        List.mem_map, List.mem_range, Fin.snoc_last, Fin.snoc_castSucc]
      rintro ⟨u, hu, hule⟩
      have hkle : k0 + 1 ≤ (v x').val - (v x).val + 1 := by omega
      have hnn := hpref (k0 + 1) (by omega) hkle
      have hle := heightDelta_le_length V (((List.ofFn w).drop (v x).val).take (k0 + 1))
      have hlen : (((List.ofFn w).drop (v x).val).take (k0 + 1)).length ≤ k0 + 1 :=
        List.length_take_le _ _
      let hNat := (heightDelta V (((List.ofFn w).drop (v x).val).take (k0 + 1))).toNat
      refine ⟨deltaEqAt V (k0 + 1) (hNat : ℤ) x, ⟨hNat, by dsimp only [hNat]; omega, rfl⟩, ?_⟩
      rw [realize_deltaEqAt V (by omega)]
      dsimp only [hNat]; omega
    · intro qFin
      simp only [realize_mulAdd0, realize_add0, realize_leOfAdd, realize_listOr, List.mem_map,
        List.mem_range, Fin.snoc_last, Fin.snoc_castSucc]
      rintro ⟨t, u, ht, hu, hule⟩
      have hql : (qFin.val + 1) * l ≤ (v x').val - (v x).val + 1 := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
      have h1 := hblk (qFin.val + 1) (Nat.succ_pos _) hql
      simp only [Nat.add_sub_cancel] at h1
      have hle := heightDelta_le_length V (((List.ofFn w).drop ((v x).val + qFin.val * l)).take l)
      have hlen : (((List.ofFn w).drop ((v x).val + qFin.val * l)).take l).length ≤ l :=
        List.length_take_le _ _
      let h0 := (heightDelta V (((List.ofFn w).drop ((v x).val + qFin.val * l)).take l) - 1).toNat
      have hs_lt : l * qFin.val < ℓ := by omega
      have hst_lt : (v x).val + l * qFin.val < ℓ := by omega
      refine ⟨⟨l * qFin.val, hs_lt⟩, ⟨(v x).val + l * qFin.val, hst_lt⟩, by simp, rfl,
        _, ⟨h0, by dsimp only [h0]; omega, rfl⟩, ?_⟩
      rw [realize_deltaEqAt V (by
        simp only [Fin.snoc_last]; rw [Nat.add_mul, one_mul, Nat.mul_comm] at hql; omega)]
      simp only [Fin.snoc_last]
      rw [Nat.mul_comm l qFin.val]
      dsimp only [h0]; omega

/-- Formula $\nu_l^-(y', y)$ (`longversion.tex:5015`): every length-`l` block going left from `y`
in `[y', y]` has `Δ ≤ -1`, and every suffix of `[y', y]` has `Δ ≤ 0`. -/
noncomputable def nuMinus {m : ℕ} (l : ℕ) (y' y : Fin m) : WordFOFormula α m :=
  and
    (listAnd <| (List.range (l * l)).map fun k0 =>
      all <| .imp
        (and (addConst0 k0 (Fin.last m) y.castSucc) (leOfAdd y'.castSucc (Fin.last m)))
        (listOr <| (List.range (k0 + 2)).map fun h : ℕ =>
          deltaEqAt V (k0 + 1) (-(h : ℤ)) (Fin.last m)))
    (all <| all <| all <| .imp
      (and (mulAdd0 l (l - 1) (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc)
        (and (add0 (Fin.last (m + 2)) (Fin.last (m + 1)).castSucc y.castSucc.castSucc.castSucc)
          (leOfAdd y'.castSucc.castSucc.castSucc (Fin.last (m + 2)))))
      (listOr <| (List.range l).map fun h0 : ℕ =>
        deltaEqAt V l (-((h0 + 1 : ℕ) : ℤ)) (Fin.last (m + 2))))

theorem isFOPlus_nuMinus {m : ℕ} (l : ℕ) (y' y : Fin m) : (nuMinus V l y' y).IsFOPlus := by
  refine isFOPlus_and (isFOPlus_listAnd ?_) (isFOPlus_all (isFOPlus_all (isFOPlus_all ⟨?_, ?_⟩)))
  · intro φ hφ
    obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hφ
    refine isFOPlus_all ⟨isFOPlus_and (isFOPlus_addConst0 _ _ _) (isFOPlus_leOfAdd _ _),
      isFOPlus_listOr ?_⟩
    intro ψ hψ; obtain ⟨h, _, rfl⟩ := List.mem_map.mp hψ
    exact isFOPlus_deltaEqAt V _ _ _
  · exact isFOPlus_and (isFOPlus_mulAdd0 _ _ _ _)
      (isFOPlus_and (isFOPlus_add0 _ _ _) (isFOPlus_leOfAdd _ _))
  · refine isFOPlus_listOr ?_
    intro ψ hψ; obtain ⟨h0, _, rfl⟩ := List.mem_map.mp hψ
    exact isFOPlus_deltaEqAt V _ _ _

theorem realize_nuMinus {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {l : ℕ} (hl : 0 < l) {y' y : Fin m} {v : Fin m → Fin ℓ}
    (hyy : (v y').val ≤ (v y).val) :
    (nuMinus V l y' y).Realize w M v ↔
      (∀ q : ℕ, 0 < q → q * l ≤ (v y).val - (v y').val + 1 →
        heightDelta V (((List.ofFn w).drop ((v y).val + 1 - q * l)).take l) ≤ -1) ∧
      (∀ p : ℕ, 1 ≤ p → p ≤ (v y).val - (v y').val + 1 →
        heightDelta V (((List.ofFn w).drop ((v y).val + 1 - p)).take p) ≤ 0) := by
  have hy_lt := (v y).isLt
  simp only [nuMinus, realize_and, realize_listAnd, realize_all, Realize]
  constructor
  · rintro ⟨hsmall, hblocks⟩
    have hblk : ∀ q : ℕ, 0 < q → q * l ≤ (v y).val - (v y').val + 1 →
        heightDelta V (((List.ofFn w).drop ((v y).val + 1 - q * l)).take l) ≤ -1 := by
      intro q hq hql
      have hq1_lt : q - 1 < ℓ := by
        have : q ≤ q * l := Nat.le_mul_of_pos_right q hl
        omega
      have ht_eq : l * (q - 1) + l = q * l := by
        cases q with | zero => omega | succ q' => rw [Nat.succ_mul, Nat.mul_comm]; simp
      have ht_lt : l * (q - 1) + (l - 1) < ℓ := by omega
      have hu_lt : (v y).val + 1 - q * l < ℓ := by omega
      have hres := hblocks ⟨q - 1, hq1_lt⟩ ⟨l * (q - 1) + (l - 1), ht_lt⟩
        ⟨(v y).val + 1 - q * l, hu_lt⟩
      simp only [realize_mulAdd0, realize_add0, realize_leOfAdd, realize_listOr, List.mem_map,
        List.mem_range, Fin.snoc_last, Fin.snoc_castSucc] at hres
      have hql_ge : l ≤ q * l := Nat.le_mul_of_pos_left l hq
      have hsum_y : (v y).val + 1 - q * l + (l * (q - 1) + (l - 1)) = (v y).val := by
        have h1 : l * (q - 1) + (l - 1) + 1 = q * l := by
          rw [add_assoc, Nat.sub_add_cancel hl]; exact ht_eq
        have h2 : q * l ≤ (v y).val + 1 := Nat.le_trans hql (by omega)
        have h3 : (v y).val + 1 - q * l + (l * (q - 1) + (l - 1)) + 1 = (v y).val + 1 := by
          rw [add_assoc, h1]; exact Nat.sub_add_cancel h2
        exact Nat.add_right_cancel h3
      have hge_y' : (v y').val ≤ (v y).val + 1 - q * l := by omega
      obtain ⟨_, ⟨h0, _, rfl⟩, hdel⟩ := hres ⟨trivial, hsum_y, hge_y'⟩
      rw [realize_deltaEqAt V (by simp only [Fin.snoc_last]; omega)] at hdel
      simp only [Fin.snoc_last] at hdel
      omega
    refine ⟨hblk, fun p hp1 hple => ?_⟩
    by_cases hp_sm : p ≤ l * l
    · have hmem := hsmall _ (List.mem_map.mpr ⟨p - 1, List.mem_range.mpr (by omega), rfl⟩)
      simp only [realize_all, Realize, realize_and, realize_addConst0, realize_leOfAdd,
        realize_listOr, List.mem_map, List.mem_range, Fin.snoc_last, Fin.snoc_castSucc] at hmem
      have hu_lt : (v y).val + 1 - p < ℓ := by omega
      obtain ⟨_, ⟨h, _, rfl⟩, hdel⟩ := hmem ⟨(v y).val + 1 - p, hu_lt⟩
        ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [realize_deltaEqAt V (by simp only [Fin.snoc_last]; omega)] at hdel
      simp only [Fin.snoc_last] at hdel
      rw [show p - 1 + 1 = p by omega] at hdel
      omega
    · let q := p / l
      let r := p % l
      have hp_eq : p = q * l + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod p l).symm
      have hr_lt : r < l := Nat.mod_lt p hl
      have hq_ge : l ≤ q := by
        by_contra hlt; have : q + 1 ≤ l := by omega
        have : q * l + r < l * l := by nlinarith
        omega
      have hsplit : ((List.ofFn w).drop ((v y).val + 1 - p)).take p =
          ((List.ofFn w).drop ((v y).val + 1 - p)).take r ++
            ((List.ofFn w).drop ((v y).val + 1 - q * l)).take (q * l) := by
        refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take, List.length_drop, List.length_ofFn] at ht₁
        rw [List.getElem_take, List.getElem_drop]
        by_cases hlt : t < r
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
          simp only [List.length_take, List.length_drop, List.length_ofFn]
          congr 1; omega
      have hblks_sum : ∀ m' : ℕ, m' * l ≤ (v y).val - (v y').val + 1 →
          heightDelta V (((List.ofFn w).drop ((v y).val + 1 - m' * l)).take (m' * l)) ≤
            -(m' : ℤ) := by
        intro m'
        induction m' with
        | zero => intro _; simp
        | succ m' ihm =>
          intro hmle
          have hsp : ((List.ofFn w).drop ((v y).val + 1 - (m' + 1) * l)).take ((m' + 1) * l) =
              ((List.ofFn w).drop ((v y).val + 1 - (m' + 1) * l)).take l ++
                ((List.ofFn w).drop ((v y).val + 1 - m' * l)).take (m' * l) := by
            refine List.ext_getElem
              (by simp only [List.length_take, List.length_drop, List.length_ofFn,
                    List.length_append]
                  rw [Nat.succ_mul] at hmle ⊢; omega) fun t ht₁ ht₂ => ?_
            simp only [List.length_take, List.length_drop, List.length_ofFn] at ht₁
            rw [List.getElem_take, List.getElem_drop]
            by_cases hlt : t < l
            · rw [List.getElem_append_left
                  (by simp only [List.length_take, List.length_drop, List.length_ofFn, lt_min_iff]
                      rw [Nat.succ_mul] at hmle ⊢; omega),
                List.getElem_take, List.getElem_drop]
            · rw [List.getElem_append_right
                  (by simp only [List.length_take, List.length_drop, List.length_ofFn,
                        min_le_iff, tsub_le_iff_right]
                      rw [Nat.succ_mul] at hmle ⊢; omega),
                List.getElem_take, List.getElem_drop]
              simp only [List.length_take, List.length_drop, List.length_ofFn]
              congr 1; rw [Nat.succ_mul] at hmle ⊢; omega
          rw [hsp, heightDelta_append]
          have h1 := ihm (by rw [Nat.succ_mul] at hmle; omega)
          have h2 := hblk (m' + 1) (Nat.succ_pos m') hmle
          push_cast; omega
      rw [hsplit, heightDelta_append]
      have h1 := hblks_sum q (by omega)
      have h2 := heightDelta_le_length V (((List.ofFn w).drop ((v y).val + 1 - p)).take r)
      have hlen_r : (((List.ofFn w).drop ((v y).val + 1 - p)).take r).length ≤ r :=
        List.length_take_le _ _
      omega
  · rintro ⟨hblk, hpref⟩
    constructor
    · intro φ hφ
      obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hφ
      simp only [realize_all, Realize, realize_and, realize_addConst0, realize_leOfAdd,
        realize_listOr, List.mem_map, List.mem_range, Fin.snoc_last, Fin.snoc_castSucc]
      intro u ⟨hu, hule⟩
      have hkle : k0 + 1 ≤ (v y).val - (v y').val + 1 := by omega
      have hnp := hpref (k0 + 1) (by omega) hkle
      have hu_eq : u.val = (v y).val + 1 - (k0 + 1) := by omega
      have hge := neg_length_le_heightDelta V (((List.ofFn w).drop u.val).take (k0 + 1))
      have hlen : (((List.ofFn w).drop u.val).take (k0 + 1)).length ≤ k0 + 1 :=
        List.length_take_le _ _
      rw [← hu_eq] at hnp
      let hNat := (-heightDelta V (((List.ofFn w).drop u.val).take (k0 + 1))).toNat
      refine ⟨deltaEqAt V (k0 + 1) (-(hNat : ℤ)) (Fin.last m),
        ⟨hNat, by dsimp only [hNat]; omega, rfl⟩, ?_⟩
      rw [realize_deltaEqAt V (by simp only [Fin.snoc_last]; omega)]
      simp only [Fin.snoc_last]
      dsimp only [hNat]; omega
    · intro qFin t u
      simp only [realize_mulAdd0, realize_add0, realize_leOfAdd, realize_listOr, List.mem_map,
        List.mem_range, Fin.snoc_last, Fin.snoc_castSucc]
      rintro ⟨ht, hu, hule⟩
      have hql : (qFin.val + 1) * l ≤ (v y).val - (v y').val + 1 := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
      have h1 := hblk (qFin.val + 1) (Nat.succ_pos _) hql
      have hu_eq : u.val = (v y).val + 1 - (qFin.val + 1) * l := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
      rw [← hu_eq] at h1
      have hge := neg_length_le_heightDelta V (((List.ofFn w).drop u.val).take l)
      have hlen : (((List.ofFn w).drop u.val).take l).length ≤ l := List.length_take_le _ _
      let h0 := (-heightDelta V (((List.ofFn w).drop u.val).take l) - 1).toNat
      refine ⟨deltaEqAt V l (-((h0 + 1 : ℕ) : ℤ)) (Fin.last (m + 2)),
        ⟨h0, by dsimp only [h0]; omega, rfl⟩, ?_⟩
      rw [realize_deltaEqAt V (by
        simp only [Fin.snoc_last]; rw [hu_eq]; rw [Nat.add_mul, one_mul] at hql ⊢; omega)]
      simp only [Fin.snoc_last]
      dsimp only [h0]; omega

end HelperFormulas

/-! ### Lemma `lem:Synchronous_element_matching` (`longversion.tex:4395`) -/

/-- **Lemma `lem:Synchronous_element_matching`** (`longversion.tex:4395`):
if `L` is a weakly length-synchronous VPL, `e ∈ O_L` is $\varphi_L(L)$-reachable, and
$\mathcal{U}_e$ is length-synchronous, then there exists an $\mathrm{FO}_\Sigma[+]$ formula
$\pi_e(x, x', y', y)$ such that for every word `w` and positions `i ≤ i' < j' ≤ j`:
1. if `w ⊨ π_e(i, i', j', j)`, then `w[i..i'] ++ w[j'..j]` is well-matched;
2. if `w[i..i'] ++ w[j'..j]` is well-matched, `(w[i..i'], w[j'..j]) ∈ U_e`, and
   `Δ(w[i..i']) > 0`, then `w ⊨ π_e(i, i', j', j)`.

(As noted in `README.md` `## Formalization Notes`, the second bullet requires
`Δ(w[i..i']) > 0`, which is assumed in the source proof at `longversion.tex:4737`.) -/
theorem synchronous_element_matching {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L)
    (hwls : IsWeaklyLengthSynchronousVPL V L)
    {e : (syntacticExtAlgebra V L).O}
    (hreach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e)
    (hls : IsLengthSynchronousSet (stabCtx (syntacticHom V L) e)) :
    ∃ π : WordFOFormula α 4, π.IsFOPlus ∧
      ∀ (w : List α) (i i' j' j : Fin w.length),
        i.val ≤ i'.val → i'.val < j'.val → j'.val ≤ j.val →
        let u := (w.drop i.val).take (i'.val - i.val + 1)
        let v := (w.drop j'.val).take (j.val - j'.val + 1)
        (π.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, i', j', j] →
          WellMatched V (u ++ v)) ∧
        (∀ hwm : WellMatched V (u ++ v),
          0 < heightDelta V u →
          (⟨u, v, hwm⟩ : Context V) ∈ stabCtx (syntacticHom V L) e →
          π.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, i', j', j]) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  obtain ⟨r, β, γ, hr_pos, hγ_pos, hprop⟩ :=
    (stabCtx_lengthSynchronous_iff_approx hwls hreach).mp hls
  let n : ℕ := r.num.natAbs
  let d : ℕ := r.den
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hn_pos : 0 < n := Int.natAbs_pos.mpr (ne_of_gt hr_num_pos)
  have hd_pos : 0 < d := r.den_pos
  have hcop : Nat.Coprime n d := r.reduced
  have hr_eq : (n : ℚ) / (d : ℚ) = r := by
    have hcast : (n : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hr_num_pos)
    calc (n : ℚ) / (d : ℚ) = ((n : ℤ) : ℚ) / (r.den : ℚ) := by push_cast; rfl
      _ = (r.num : ℚ) / (r.den : ℚ) := by rw [hcast]
      _ = r := Rat.num_div_den r
  obtain ⟨μTilde, hμTilde_fo, hμTilde_lang⟩ := heightBoundLang_isFOPlus (n + d) β
  let π : WordFOFormula α 4 :=
    and (ratioEq n d 0 1 2 3)
      (and (relativizePrefix V n d μTilde)
        (and (nuPlus V γ 0 1) (nuMinus V γ 2 3)))
  have hπ_fo : π.IsFOPlus :=
    isFOPlus_and (isFOPlus_ratioEq n d 0 1 2 3)
      (isFOPlus_and (isFOPlus_relativizePrefix V n d μTilde hμTilde_fo)
        (isFOPlus_and (isFOPlus_nuPlus V γ 0 1) (isFOPlus_nuMinus V γ 2 3)))
  refine ⟨π, hπ_fo, fun w i i' j' j hii' hi'j' hj'j => ?_⟩
  intro u v
  let wf : Fin w.length → α := fun k => w[k]
  have hofFn : List.ofFn wf = w :=
    List.ext_getElem (by simp) fun t _ _ => by simp [wf]
  -- Helper connecting `relativizePrefix V n d μTilde` to condition (ii) when ratio holds.
  have hrel_iff : ∀ (L : ℕ), i'.val - i.val + 1 = L * n → j.val - j'.val + 1 = L * d →
      ((relativizePrefix V n d μTilde).Realize wf (fun _ _ => False) ![i, i', j', j] ↔
        heightDelta V (u ++ v) = 0 ∧
        ∀ k, 1 ≤ k → k ≤ L →
          -(β : ℤ) ≤ heightDelta V ((w.drop i.val).take (k * n) ++
              (w.drop (j.val + 1 - k * d)).take (k * d)) ∧
          heightDelta V ((w.drop i.val).take (k * n) ++
              (w.drop (j.val + 1 - k * d)).take (k * d)) ≤ (β : ℤ)) := by
    intro L hLn hLd
    have hLle : L ≤ w.length := by
      have : L ≤ L * n := Nat.le_mul_of_pos_right L hn_pos
      have := i'.isLt; omega
    let blkDelta : Fin L → ℤ := fun z =>
      heightDelta V ((w.drop (i.val + z.val * n)).take n) +
      heightDelta V ((w.drop (j.val + 1 - (z.val + 1) * d)).take d)
    have hblk_bd : ∀ z : Fin L, -((n + d : ℕ) : ℤ) ≤ blkDelta z ∧
        blkDelta z ≤ ((n + d : ℕ) : ℤ) := by
      intro z
      have h1 := neg_length_le_heightDelta V ((w.drop (i.val + z.val * n)).take n)
      have h2 := heightDelta_le_length V ((w.drop (i.val + z.val * n)).take n)
      have h3 := neg_length_le_heightDelta V ((w.drop (j.val + 1 - (z.val + 1) * d)).take d)
      have h4 := heightDelta_le_length V ((w.drop (j.val + 1 - (z.val + 1) * d)).take d)
      have hl1 : ((w.drop (i.val + z.val * n)).take n).length ≤ n := List.length_take_le _ _
      have hl2 : ((w.drop (j.val + 1 - (z.val + 1) * d)).take d).length ≤ d :=
        List.length_take_le _ _
      dsimp only [blkDelta]; push_cast; omega
    let wtilde : Fin L → Fin (2 * (n + d) + 1) := fun z =>
      ⟨(blkDelta z + ((n + d : ℕ) : ℤ)).toNat, by have := hblk_bd z; omega⟩
    have hwtilde : ∀ z : Fin L, deltaP (n + d) (wtilde z) =
        heightDelta V (((List.ofFn wf).drop (i.val + z.val * n)).take n) +
        heightDelta V (((List.ofFn wf).drop (j.val + 1 - (z.val + 1) * d)).take d) := by
      intro z
      rw [hofFn]; simp only [deltaP_eq, wtilde, blkDelta]
      have := hblk_bd z; dsimp only [blkDelta] at this; omega
    have happend_eq : Fin.append ![i, i', j', j]
        (fun k : Fin 0 => (⟨((Fin.elim0 k : Fin L)).val, by omega⟩ : Fin w.length)) =
        ![i, i', j', j] := by
      funext t; fin_cases t <;> rfl
    have hrel := realize_relativizePrefix V (M := fun _ _ => False) hn_pos hd_pos hii' hj'j hLn hLd
      hLle wtilde hwtilde μTilde hμTilde_fo Fin.elim0
    rw [happend_eq] at hrel
    have hmem_lang : μTilde.Realize wtilde (fun _ _ => False) Fin.elim0 ↔
        List.ofFn wtilde ∈ heightBoundLang (n + d) β := by
      rw [← hμTilde_lang]
      change _ ↔ μTilde.Realize (fun k : Fin (List.ofFn wtilde).length => (List.ofFn wtilde)[k])
        (fun _ _ => False) Fin.elim0
      have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → Fin (2 * (n + d) + 1))
          (g : Fin b → Fin (2 * (n + d) + 1)),
          (∀ t : Fin a, f t = g (Fin.cast hab t)) →
          (μTilde.Realize f (fun _ _ => False) Fin.elim0 ↔
            μTilde.Realize g (fun _ _ => False) Fin.elim0) := by
        intro a b hab f g hfg; subst hab; have hfg' : f = g := funext hfg; rw [hfg']
      exact hcast (List.length_ofFn (f := wtilde)).symm wtilde _ (fun t => by simp)
    -- Prefix sum of `List.ofFn wtilde` equals `heightDelta` of the first `k` left+right blocks!
    have hpref_sum : ∀ k ≤ L,
        deltaPList (n + d) ((List.ofFn wtilde).take k) =
          heightDelta V ((w.drop i.val).take (k * n) ++
            (w.drop (j.val + 1 - k * d)).take (k * d)) := by
      intro k
      induction k with
      | zero => intro _; simp [deltaPList_nil]
      | succ k ih =>
        intro hkle
        have htake_wt : (List.ofFn wtilde).take (k + 1) =
            (List.ofFn wtilde).take k ++ [wtilde ⟨k, by omega⟩] := by
          refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
          simp only [List.length_take, List.length_ofFn] at ht₁
          by_cases hlt : t < k
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
          · have htk : t = k := by omega
            subst t
            rw [List.getElem_append_right (by simp), List.getElem_take, List.getElem_ofFn]
            simp only [List.length_take, List.length_ofFn, min_eq_left (by omega : k ≤ L),
              List.getElem_singleton]
        have hspL : (w.drop i.val).take ((k + 1) * n) =
            (w.drop i.val).take (k * n) ++ (w.drop (i.val + k * n)).take n := by
          have hi'_lt := i'.isLt
          refine List.ext_getElem
            (by simp only [List.length_take, List.length_drop, List.length_append]
                rw [Nat.succ_mul]; omega) fun t ht₁ ht₂ => ?_
          simp only [List.length_take, List.length_drop] at ht₁
          rw [List.getElem_take, List.getElem_drop]
          by_cases hlt : t < k * n
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
            simp only [List.length_take, List.length_drop]
            congr 1; omega
        have hspR : (w.drop (j.val + 1 - (k + 1) * d)).take ((k + 1) * d) =
            (w.drop (j.val + 1 - (k + 1) * d)).take d ++
              (w.drop (j.val + 1 - k * d)).take (k * d) := by
          have hj_lt := j.isLt
          have hkd : (k + 1) * d ≤ L * d := Nat.mul_le_mul_right d hkle
          refine List.ext_getElem
            (by simp only [List.length_take, List.length_drop, List.length_append]
                rw [Nat.succ_mul] at hkd ⊢; omega) fun t ht₁ ht₂ => ?_
          simp only [List.length_take, List.length_drop] at ht₁
          rw [List.getElem_take, List.getElem_drop]
          by_cases hlt : t < d
          · rw [List.getElem_append_left
                (by simp only [List.length_take, List.length_drop, lt_min_iff]
                    rw [Nat.succ_mul] at hkd ⊢; omega),
              List.getElem_take, List.getElem_drop]
          · rw [List.getElem_append_right
                (by simp only [List.length_take, List.length_drop, min_le_iff, tsub_le_iff_right]
                    rw [Nat.succ_mul] at hkd ⊢; omega),
              List.getElem_take, List.getElem_drop]
            simp only [List.length_take, List.length_drop]
            congr 1; rw [Nat.succ_mul] at hkd ⊢; omega
        rw [htake_wt, deltaPList_append, ih (by omega),
          show deltaPList (n + d) [wtilde ⟨k, by omega⟩] = deltaP (n + d) (wtilde ⟨k, by omega⟩)
            by simp [deltaPList_eq_sum],
          hwtilde ⟨k, by omega⟩, hofFn, heightDelta_append, heightDelta_append, hspL, hspR,
          heightDelta_append, heightDelta_append]
        ring
    rw [hrel, hmem_lang]
    change (deltaPList (n + d) (List.ofFn wtilde) = 0 ∧
        ∀ k ≤ (List.ofFn wtilde).length,
          -(β : ℤ) ≤ deltaPList (n + d) ((List.ofFn wtilde).take k) ∧
          deltaPList (n + d) ((List.ofFn wtilde).take k) ≤ (β : ℤ)) ↔ _
    rw [List.length_ofFn]
    have hfull_eq : deltaPList (n + d) (List.ofFn wtilde) = heightDelta V (u ++ v) := by
      have h1 := hpref_sum L le_rfl
      rw [List.take_of_length_le (by simp), ← hLn, ← hLd] at h1
      have hsub : j.val + 1 - (j.val - j'.val + 1) = j'.val := by omega
      rw [hsub] at h1; exact h1
    rw [hfull_eq]
    constructor
    · rintro ⟨h0, hall⟩
      refine ⟨h0, fun k hk1 hkL => ?_⟩
      simpa [hpref_sum k hkL] using hall k hkL
    · rintro ⟨h0, hall⟩
      refine ⟨h0, fun k hkL => ?_⟩
      cases k with
      | zero => simp [deltaPList_nil]
      | succ k => simpa [hpref_sum (k + 1) hkL] using hall (k + 1) (Nat.succ_pos k) hkL
  constructor
  · -- Direction 1: `π` holds ⇒ `WellMatched V (u ++ v)`.
    intro hπ
    simp only [π, realize_and] at hπ
    obtain ⟨hrat, hμ, hnuP, hnuM⟩ := hπ
    rw [realize_ratioEq hn_pos hd_pos hcop hii' hj'j] at hrat
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrat
    have hndvd : n ∣ (i'.val - i.val + 1) :=
      hcop.dvd_of_dvd_mul_right ⟨j.val - j'.val + 1, by linarith⟩
    obtain ⟨L, hLn0⟩ := hndvd
    have hLn : i'.val - i.val + 1 = L * n := by rw [Nat.mul_comm]; exact hLn0
    have hLd : j.val - j'.val + 1 = L * d := by
      have : n * (L * d) = n * (j.val - j'.val + 1) := by
        calc n * (L * d) = (L * n) * d := by ring
          _ = (i'.val - i.val + 1) * d := by rw [← hLn]
          _ = (j.val - j'.val + 1) * n := hrat
          _ = n * (j.val - j'.val + 1) := Nat.mul_comm _ _
      exact (Nat.eq_of_mul_eq_mul_left hn_pos this).symm
    have h0 := ((hrel_iff L hLn hLd).mp hμ).1
    have hprefP := ((realize_nuPlus V hγ_pos hii').mp hnuP).2
    have hprefM := ((realize_nuMinus V hγ_pos hj'j).mp hnuM).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hprefP hprefM
    rw [wellMatched_iff_heightDelta]
    refine ⟨h0, fun p q hpq => ?_⟩
    have hu_len : u.length = i'.val - i.val + 1 := by
      have := i'.isLt; simp [u]; omega
    have hv_len : v.length = j.val - j'.val + 1 := by
      have := j.isLt; simp [v]; omega
    by_cases hp0 : p.length = 0
    · rw [List.eq_nil_of_length_eq_zero hp0, WellMatched.nil.heightDelta_eq_zero]
    · by_cases hple : p.length ≤ u.length
      · have hp_eq : p = (w.drop i.val).take p.length := by
          have h1 := congrArg (List.take p.length) hpq
          rw [List.take_left, List.take_append_of_le_length hple] at h1
          simpa [u, List.take_take, min_eq_left (by omega : p.length ≤ i'.val - i.val + 1)]
            using h1.symm
        rw [hp_eq]
        simpa [hofFn] using hprefP p.length (by omega) (by omega)
      · have hq_len : q.length = u.length + v.length - p.length := by
          have := congrArg List.length hpq; simp at this; omega
        by_cases hq0 : q.length = 0
        · have hpu : p = u ++ v := by
            rw [List.eq_nil_of_length_eq_zero hq0, List.append_nil] at hpq; exact hpq.symm
          rw [hpu, h0]
        · have hq_eq : q = (w.drop (j.val + 1 - q.length)).take q.length := by
            have h1 := congrArg (List.drop p.length) hpq
            rw [List.drop_left, List.drop_append,
              List.drop_eq_nil_of_le (by omega : u.length ≤ p.length), List.nil_append] at h1
            have hdrop_v : v.drop (p.length - u.length) =
                (w.drop (j.val + 1 - q.length)).take q.length := by
              have hj_lt := j.isLt
              refine List.ext_getElem (by simp [v]; omega) fun t ht₁ ht₂ => ?_
              simp only [v, List.getElem_drop, List.getElem_take]
              congr 1; omega
            exact h1.symm.trans hdrop_v
          have hq_le0 : heightDelta V q ≤ 0 := by
            rw [hq_eq]
            simpa [hofFn] using hprefM q.length (by omega) (by omega)
          rw [hpq, heightDelta_append] at h0
          omega
  · -- Direction 2: `u ++ v` well-matched, `Δ(u) > 0`, `(u, v) ∈ U_e` ⇒ `π` holds.
    intro hwm hdu hc_mem
    have hspec := hprop ⟨u, v, hwm⟩ hc_mem (by rw [Context.delta_eq]; exact hdu)
    have hu_len : u.length = i'.val - i.val + 1 := by
      have := i'.isLt; simp [u]; omega
    have hv_len : v.length = j.val - j'.val + 1 := by
      have := j.isLt; simp [v]; omega
    have hrat_nat : (i'.val - i.val + 1) * d = (j.val - j'.val + 1) * n := by
      have h1 : (u.length : ℚ) / (v.length : ℚ) = (n : ℚ) / (d : ℚ) := hspec.1.trans hr_eq.symm
      have hv_ne : (v.length : ℚ) ≠ 0 := by rw [hv_len]; positivity
      have hd_ne : (d : ℚ) ≠ 0 := by positivity
      rw [div_eq_div_iff hv_ne hd_ne, hu_len, hv_len] at h1
      have h2 : ((i'.val - i.val + 1 : ℕ) : ℚ) * (d : ℚ) =
          ((j.val - j'.val + 1 : ℕ) : ℚ) * (n : ℚ) := by linarith
      exact_mod_cast h2
    have hndvd : n ∣ (i'.val - i.val + 1) :=
      hcop.dvd_of_dvd_mul_right ⟨j.val - j'.val + 1, by linarith⟩
    obtain ⟨L, hLn0⟩ := hndvd
    have hLn : i'.val - i.val + 1 = L * n := by rw [Nat.mul_comm]; exact hLn0
    have hLd : j.val - j'.val + 1 = L * d := by
      have : n * (L * d) = n * (j.val - j'.val + 1) := by
        calc n * (L * d) = (L * n) * d := by ring
          _ = (i'.val - i.val + 1) * d := by rw [← hLn]
          _ = (j.val - j'.val + 1) * n := hrat_nat
          _ = n * (j.val - j'.val + 1) := Nat.mul_comm _ _
      exact (Nat.eq_of_mul_eq_mul_left hn_pos this).symm
    simp only [π, realize_and]
    refine ⟨(realize_ratioEq hn_pos hd_pos hcop hii' hj'j).mpr hrat_nat, ?_, ?_, ?_⟩
    · -- Condition (ii): `relativizePrefix V n d μTilde`
      refine (hrel_iff L hLn hLd).mpr ⟨hwm.heightDelta_eq_zero, fun k hk1 hkL => ?_⟩
      let u' := (w.drop i.val).take (k * n)
      let v' := (w.drop (j.val + 1 - k * d)).take (k * d)
      have hu'_len : u'.length = k * n := by
        have := i'.isLt; have : k * n ≤ L * n := Nat.mul_le_mul_right n hkL
        simp [u']; omega
      have hv'_len : v'.length = k * d := by
        have := j.isLt; have : k * d ≤ L * d := Nat.mul_le_mul_right d hkL
        simp [v']; omega
      have hu'_ne : u' ≠ [] :=
        List.ne_nil_of_length_pos (by rw [hu'_len]; exact Nat.mul_pos (by omega) hn_pos)
      have hv'_ne : v' ≠ [] :=
        List.ne_nil_of_length_pos (by rw [hv'_len]; exact Nat.mul_pos (by omega) hd_pos)
      have hu_sp : u = u' ++ u.drop (k * n) := by
        have hle : k * n ≤ i'.val - i.val + 1 := by rw [hLn]; exact Nat.mul_le_mul_right n hkL
        have htk : u.take (k * n) = u' := by simp [u, u', List.take_take, min_eq_left hle]
        rw [← htk, List.take_append_drop]
      have hv_sp : v = v.take (v.length - k * d) ++ v' := by
        have hle : k * d ≤ j.val - j'.val + 1 := by rw [hLd]; exact Nat.mul_le_mul_right d hkL
        have hdr : v.drop (v.length - k * d) = v' := by
          have hj_lt := j.isLt
          refine List.ext_getElem (by simp [v, hv_len, hv'_len]; omega) fun t ht₁ ht₂ => ?_
          simp only [v, v', List.getElem_drop, List.getElem_take]
          congr 1; rw [hv_len]; omega
        rw [← hdr, List.take_append_drop]
      have hrat' : (u'.length : ℚ) / (v'.length : ℚ) = r := by
        rw [hu'_len, hv'_len, ← hr_eq]
        have hk_ne : (k : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hk_ne]
      have hbd := hspec.2.1 u' v' (u.drop (k * n)) (v.take (v.length - k * d)) hu'_ne hv'_ne
        hu_sp hv_sp hrat'
      dsimp only [u', v'] at hbd
      rw [heightDelta_append]; omega
    · -- Condition (iii): `nuPlus V γ 0 1`
      refine (realize_nuPlus V hγ_pos hii').mpr ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun q hq hqγ => ?_, fun p hp1 hple => ?_⟩
      · rw [hofFn]
        let fac := (w.drop (i.val + (q - 1) * γ)).take γ
        have hfac_len : fac.length = γ := by
          have := i'.isLt
          have h1 : (q - 1) * γ + γ = q * γ := by
            cases q with | zero => omega | succ q' => simp [Nat.succ_mul]
          simp [fac]; omega
        have hfac_sp : u = u.take ((q - 1) * γ) ++ fac ++ u.drop (q * γ) := by
          have hi'_lt := i'.isLt
          have h1 : (q - 1) * γ + γ = q * γ := by
            cases q with | zero => omega | succ q' => simp [Nat.succ_mul]
          rw [List.append_assoc]
          refine List.ext_getElem (by simp [hu_len, hfac_len]; omega) fun t ht₁ ht₂ => ?_
          by_cases hlt1 : t < (q - 1) * γ
          · have ht_lt : t < (u.take ((q - 1) * γ)).length := by
              rw [List.length_take, hu_len]; omega
            rw [List.getElem_append_left ht_lt]
            exact (List.getElem_take (xs := u) (i := t) (h := ht_lt)).symm
          · rw [List.getElem_append_right (by simp [hu_len]; omega)]
            by_cases hlt2 : t < q * γ
            · rw [List.getElem_append_left (by simp [hu_len, hfac_len]; omega)]
              simp only [u, fac, List.getElem_take, List.getElem_drop, List.length_take, hu_len,
                min_eq_left (by omega : (q - 1) * γ ≤ i'.val - i.val + 1)]
              congr 1; omega
            · rw [List.getElem_append_right (by simp [hu_len, hfac_len]; omega),
                List.getElem_drop]
              simp only [List.length_take, hu_len, hfac_len,
                min_eq_left (by omega : (q - 1) * γ ≤ i'.val - i.val + 1)]
              congr 1; omega
        exact hspec.2.2.1 _ fac _ hfac_sp hfac_len
      · rw [hofFn]
        have hpre : u ++ v = (w.drop i.val).take p ++ (u.drop p ++ v) := by
          have htk : u.take p = (w.drop i.val).take p := by
            simp [u, List.take_take, min_eq_left hple]
          rw [← List.append_assoc, ← htk, List.take_append_drop]
        exact (wellMatched_iff_heightDelta.mp hwm).2 _ _ hpre
    · -- Condition (iv): `nuMinus V γ 2 3`
      refine (realize_nuMinus V hγ_pos hj'j).mpr ?_
      simp only [Matrix.cons_val]
      refine ⟨fun q hq hqγ => ?_, fun p hp1 hple => ?_⟩
      · rw [hofFn]
        let fac := (w.drop (j.val + 1 - q * γ)).take γ
        have hfac_len : fac.length = γ := by
          have := j.isLt
          have h1 : (q - 1) * γ + γ = q * γ := by
            cases q with | zero => omega | succ q' => simp [Nat.succ_mul]
          simp [fac]; omega
        have hfac_sp : v = v.take (v.length - q * γ) ++ fac ++
            v.drop (v.length - (q - 1) * γ) := by
          have hj_lt := j.isLt
          have h1 : (q - 1) * γ + γ = q * γ := by
            cases q with | zero => omega | succ q' => simp [Nat.succ_mul]
          rw [List.append_assoc]
          refine List.ext_getElem (by simp [hv_len, hfac_len]; omega) fun t ht₁ ht₂ => ?_
          by_cases hlt1 : t < v.length - q * γ
          · have ht_lt : t < (v.take (v.length - q * γ)).length := by
              rw [List.length_take, hv_len]; omega
            rw [List.getElem_append_left ht_lt]
            exact (List.getElem_take (xs := v) (i := t) (h := ht_lt)).symm
          · rw [List.getElem_append_right (by simp [hv_len]; omega)]
            by_cases hlt2 : t < v.length - (q - 1) * γ
            · rw [List.getElem_append_left (by simp [hv_len, hfac_len]; omega)]
              simp only [v, fac, List.getElem_take, List.getElem_drop, List.length_take, hv_len,
                min_eq_left (by omega : j.val - j'.val + 1 - q * γ ≤ j.val - j'.val + 1)]
              congr 1; omega
            · rw [List.getElem_append_right (by simp [hv_len, hfac_len]; omega),
                List.getElem_drop]
              simp only [List.length_take, hv_len, hfac_len,
                min_eq_left (by omega : j.val - j'.val + 1 - q * γ ≤ j.val - j'.val + 1)]
              congr 1; omega
        exact hspec.2.2.2 _ fac _ hfac_sp hfac_len
      · rw [hofFn]
        have hsuf : u ++ v = (u ++ v.take (v.length - p)) ++ (w.drop (j.val + 1 - p)).take p := by
          have hdr : v.drop (v.length - p) = (w.drop (j.val + 1 - p)).take p := by
            have hj_lt := j.isLt
            refine List.ext_getElem (by simp [v, hv_len]; omega) fun t ht₁ ht₂ => ?_
            simp only [v, List.getElem_drop, List.getElem_take]
            congr 1; rw [hv_len]; omega
          rw [List.append_assoc, ← hdr, List.take_append_drop]
        have h0 := hwm.heightDelta_eq_zero
        have hnn := (wellMatched_iff_heightDelta.mp hwm).2 _ _ hsuf
        rw [hsuf, heightDelta_append] at h0
        omega

end Papers.arxiv_2302_13116
