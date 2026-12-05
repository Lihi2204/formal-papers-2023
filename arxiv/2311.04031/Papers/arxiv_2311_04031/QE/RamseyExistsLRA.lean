module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.QE.RamseyExistsLIA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eliminating Existential Quantifiers under Ramsey in LRA and `LRA_ℚ`

This module formalizes the Linear Real Arithmetic (and rational `LRA_ℚ`) portion of Section 3
(`sec:qe`, `main.tex:969-1017`), proved uniformly over any linearly ordered field `K` (covering
both `ℝ` and `ℚ`):

* **Lemma `lem:qe-real-single`** (`main.tex:979-987`): eliminating a single existential variable
  `w` under a Ramsey quantifier via Fourier–Motzkin QE, DNF splitting, equality substitution, and
  interval midpoints.
* **Theorem `thm:qe-real`** (`main.tex:971-976`): eliminating an arbitrary block `∃ w` of
  existential variables under a Ramsey quantifier in LRA and `LRA_ℚ`.

## Main results

* `Papers.arxiv_2311_04031.ramsey_exists_real_single`: **Lemma `lem:qe-real-single`**.
* `Papers.arxiv_2311_04031.ramsey_exists_real`: **Theorem `thm:qe-real`**.
* `Papers.arxiv_2311_04031.ramsey_exists_real_ex`: specialization to `RamseyLinInput`.
-/

public section

namespace Papers.arxiv_2311_04031

private theorem ramsey_exists_lra_conj {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d m : ℕ} (z : Fin m → K) (conj : List LinAtom)
    (hclique : HasInfiniteClique fun x y : Fin d → K =>
      ∃ w : K, ∀ a ∈ conj, a.eval (extend4 x y z (fun _ : Fin 1 => w))) :
    HasInfiniteClique fun p q : (Fin d → K) × K × K =>
      (∀ a ∈ conj, a.eval (extend4 p.1 q.1 z (fun _ : Fin 1 => p.2.1 + q.2.2))) ∧ p.1 ≠ q.1 := by
  classical
  set v := 2 * d + m
  let eqs : List LinExpr := conj.filterMap fun
    | .eq e => if e.coeff v ≠ 0 then some e else none
    | _ => none
  let lower : List LinExpr := conj.filterMap fun
    | .lt e => if e.coeff v < 0 then some e else none
    | _ => none
  let upper : List LinExpr := conj.filterMap fun
    | .lt e => if 0 < e.coeff v then some e else none
    | _ => none
  let b1Term : LinExpr → (Fin d → K) → K := fun e x =>
    -(e.xPart d x) / (e.coeff v : K)
  let b2Term : LinExpr → (Fin d → K) → K := fun e y =>
    -(e.yPart d y + e.zPart d m z) / (e.coeff v : K)
  let boundVal : LinExpr → (Fin d → K) → (Fin d → K) → K := fun e x y =>
    -(e.xPart d x + e.yPart d y + e.zPart d m z) / (e.coeff v : K)
  have hbound_split : ∀ (e : LinExpr) (x y : Fin d → K),
      b1Term e x + b2Term e y = boundVal e x y := fun e x y => by
    dsimp only [b1Term, b2Term, boundVal]
    rw [← add_div]; congr 1; ring
  have heq_iff : ∀ (e : LinExpr) (x y : Fin d → K) (w : K), e.coeff v ≠ 0 →
      (e.eval (extend4 x y z (fun _ : Fin 1 => w)) = 0 ↔ w = boundVal e x y) := by
    intro e x y w hc
    have hcK : (e.coeff v : K) ≠ 0 := Int.cast_ne_zero.mpr hc
    rw [LinExpr.eval_extend4_one]
    dsimp only [boundVal, v] at hcK ⊢
    constructor
    · intro h
      field_simp [hcK]
      linarith
    · intro h
      rw [h]
      have hmul : (e.coeff (2 * d + m) : K) *
          (-(e.xPart d x + e.yPart d y + e.zPart d m z) / (e.coeff (2 * d + m) : K)) =
          -(e.xPart d x + e.yPart d y + e.zPart d m z) := mul_div_cancel₀ _ hcK
      linarith
  have hlo_iff : ∀ (e : LinExpr) (x y : Fin d → K) (w : K), e.coeff v < 0 →
      (e.eval (extend4 x y z (fun _ : Fin 1 => w)) < 0 ↔ boundVal e x y < w) := by
    intro e x y w hc
    have hcK : (e.coeff v : K) < 0 := Int.cast_lt_zero.mpr hc
    have hc0 : (e.coeff v : K) ≠ 0 := ne_of_lt hcK
    rw [LinExpr.eval_extend4_one]
    dsimp only [boundVal, v] at hcK hc0 ⊢
    have hmul : (e.coeff (2 * d + m) : K) *
        (-(e.xPart d x + e.yPart d y + e.zPart d m z) / (e.coeff (2 * d + m) : K)) =
        -(e.xPart d x + e.yPart d y + e.zPart d m z) := mul_div_cancel₀ _ hc0
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hup_iff : ∀ (e : LinExpr) (x y : Fin d → K) (w : K), 0 < e.coeff v →
      (e.eval (extend4 x y z (fun _ : Fin 1 => w)) < 0 ↔ w < boundVal e x y) := by
    intro e x y w hc
    have hcK : (0 : K) < (e.coeff v : K) := Int.cast_pos.mpr hc
    have hc0 : (e.coeff v : K) ≠ 0 := ne_of_gt hcK
    rw [LinExpr.eval_extend4_one]
    dsimp only [boundVal, v] at hcK hc0 ⊢
    have hmul : (e.coeff (2 * d + m) : K) *
        (-(e.xPart d x + e.yPart d y + e.zPart d m z) / (e.coeff (2 * d + m) : K)) =
        -(e.xPart d x + e.yPart d y + e.zPart d m z) := mul_div_cancel₀ _ hc0
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  obtain ⟨a, ha_inj, ha_edge⟩ := hclique
  by_cases heq_ne : eqs ≠ []
  · -- Case 1: There is an equality constraining `w` uniquely
    have hpos : 0 < eqs.length := List.length_pos_iff.mpr heq_ne
    let e₀ : LinExpr := eqs[0]'hpos
    have he₀_mem : LinAtom.eq e₀ ∈ conj ∧ e₀.coeff v ≠ 0 := by
      have hmem : e₀ ∈ eqs := List.getElem_mem hpos
      obtain ⟨atom, hatom, hsome⟩ := List.mem_filterMap.mp hmem
      cases atom with
      | lt _ => simp at hsome
      | eq e' =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
        rcases hsome with ⟨hc, rfl⟩
        exact ⟨hatom, hc⟩
    refine ⟨fun i => (a i, b1Term e₀ (a i), b2Term e₀ (a i)),
      fun i j h => ha_inj (congrArg Prod.fst h), fun i j hij => ?_⟩
    obtain ⟨w, hw⟩ := ha_edge hij
    have hw_eq : w = boundVal e₀ (a i) (a j) :=
      (heq_iff e₀ (a i) (a j) w he₀_mem.2).mp (hw (.eq e₀) he₀_mem.1)
    rw [hbound_split, ← hw_eq]
    exact ⟨hw, fun h => ne_of_lt hij (ha_inj h)⟩
  · push Not at heq_ne
    -- When `eqs = []`, every `.eq e ∈ conj` has `e.coeff v = 0`
    have heq_zero : ∀ e : LinExpr, LinAtom.eq e ∈ conj → e.coeff v = 0 := by
      intro e he
      by_contra hc
      have hmem : e ∈ eqs := List.mem_filterMap.mpr ⟨.eq e, he, by simp [hc]⟩
      rw [heq_ne] at hmem; simp at hmem
    have hcheck_conj : ∀ (x y : Fin d → K) (w w' : K),
        (∀ atom ∈ conj, atom.eval (extend4 x y z (fun _ : Fin 1 => w))) →
        (∀ e ∈ lower, boundVal e x y < w') →
        (∀ e ∈ upper, w' < boundVal e x y) →
        ∀ atom ∈ conj, atom.eval (extend4 x y z (fun _ : Fin 1 => w')) := by
      intro x y w w' hw hlo hup atom hatom
      cases atom with
      | eq e =>
        have hc := heq_zero e hatom
        have h0 := hw (.eq e) hatom
        simp only [LinAtom.eval_eq, LinExpr.eval_extend4_one] at h0 ⊢
        dsimp only [v] at hc
        rw [hc] at h0 ⊢
        simpa only [Int.cast_zero, zero_mul, add_zero] using h0
      | lt e =>
        by_cases hneg : e.coeff v < 0
        · exact (hlo_iff e x y w' hneg).mpr (hlo e (List.mem_filterMap.mpr
            ⟨.lt e, hatom, by simp [hneg]⟩))
        · by_cases hpos : 0 < e.coeff v
          · exact (hup_iff e x y w' hpos).mpr (hup e (List.mem_filterMap.mpr
              ⟨.lt e, hatom, by simp [hpos]⟩))
          · have hc : e.coeff v = 0 := by omega
            have h0 := hw (.lt e) hatom
            simp only [LinAtom.eval_lt, LinExpr.eval_extend4_one] at h0 ⊢
            dsimp only [v] at hc
            rw [hc] at h0 ⊢
            simpa only [Int.cast_zero, zero_mul, add_zero] using h0
    have hlower_mem : ∀ e ∈ lower, LinAtom.lt e ∈ conj ∧ e.coeff v < 0 := by
      intro e he
      obtain ⟨atom, hatom, hsome⟩ := List.mem_filterMap.mp he
      cases atom with
      | lt e' =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
        rcases hsome with ⟨hc, rfl⟩; exact ⟨hatom, hc⟩
      | eq _ => simp at hsome
    have hupper_mem : ∀ e ∈ upper, LinAtom.lt e ∈ conj ∧ 0 < e.coeff v := by
      intro e he
      obtain ⟨atom, hatom, hsome⟩ := List.mem_filterMap.mp he
      cases atom with
      | lt e' =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
        rcases hsome with ⟨hc, rfl⟩; exact ⟨hatom, hc⟩
      | eq _ => simp at hsome
    by_cases hlo_ne : lower ≠ []
    · let colMax : ℕ → ℕ → Fin lower.length := fun i j =>
        Classical.choose (exists_max_fin hlo_ne fun k => boundVal (lower[k.val]'k.isLt) (a i) (a j))
      obtain ⟨kMax, φ₁, hφ₁_mono, hkMax⟩ := ramsey_subseq colMax
      let eMax : LinExpr := lower[kMax.val]'kMax.isLt
      have hmax_spec : ∀ i j, i < j → ∀ e ∈ lower,
          boundVal e (a (φ₁ i)) (a (φ₁ j)) ≤ boundVal eMax (a (φ₁ i)) (a (φ₁ j)) := by
        intro i j hij e he
        rw [List.mem_iff_getElem] at he
        obtain ⟨idx, hidx, rfl⟩ := he
        have hspec := Classical.choose_spec
          (exists_max_fin hlo_ne fun k => boundVal (lower[k.val]'k.isLt) (a (φ₁ i)) (a (φ₁ j)))
        have hk := hkMax hij
        dsimp only [colMax] at hk
        have hle := hspec ⟨idx, hidx⟩
        rw [hk] at hle
        exact hle
      have heMax := hlower_mem eMax (List.getElem_mem kMax.isLt)
      by_cases hup_ne : upper ≠ []
      · -- Case 2: Both lower and upper bounds — take midpoint of tightest interval
        let colMin : ℕ → ℕ → Fin upper.length := fun i j =>
          Classical.choose (exists_min_fin hup_ne fun k =>
            boundVal (upper[k.val]'k.isLt) (a (φ₁ i)) (a (φ₁ j)))
        obtain ⟨kMin, φ₂, hφ₂_mono, hkMin⟩ := ramsey_subseq colMin
        let eMin : LinExpr := upper[kMin.val]'kMin.isLt
        have hmin_spec : ∀ i j, i < j → ∀ e ∈ upper,
            boundVal eMin (a (φ₁ (φ₂ i))) (a (φ₁ (φ₂ j))) ≤
              boundVal e (a (φ₁ (φ₂ i))) (a (φ₁ (φ₂ j))) := by
          intro i j hij e he
          rw [List.mem_iff_getElem] at he
          obtain ⟨idx, hidx, rfl⟩ := he
          have hspec := Classical.choose_spec
            (exists_min_fin hup_ne fun k =>
              boundVal (upper[k.val]'k.isLt) (a (φ₁ (φ₂ i))) (a (φ₁ (φ₂ j))))
          have hk := hkMin hij
          dsimp only [colMin] at hk
          have hle := hspec ⟨idx, hidx⟩
          rw [hk] at hle
          exact hle
        have heMin := hupper_mem eMin (List.getElem_mem kMin.isLt)
        let a' : ℕ → Fin d → K := fun i => a (φ₁ (φ₂ i))
        let b1 : ℕ → K := fun i => (b1Term eMax (a' i) + b1Term eMin (a' i)) / 2
        let b2 : ℕ → K := fun i => (b2Term eMax (a' i) + b2Term eMin (a' i)) / 2
        refine ⟨fun i => (a' i, b1 i, b2 i),
          fun i j h => hφ₂_mono.injective (hφ₁_mono.injective (ha_inj (congrArg Prod.fst h))),
          fun i j hij => ?_⟩
        have hij2 : φ₂ i < φ₂ j := hφ₂_mono hij
        have hij1 : φ₁ (φ₂ i) < φ₁ (φ₂ j) := hφ₁_mono hij2
        have hne : a' i ≠ a' j := fun h => ne_of_lt hij1 (ha_inj h)
        obtain ⟨w, hw⟩ := ha_edge hij1
        have hlo_w : boundVal eMax (a' i) (a' j) < w :=
          (hlo_iff eMax (a' i) (a' j) w heMax.2).mp (hw (.lt eMax) heMax.1)
        have hup_w : w < boundVal eMin (a' i) (a' j) :=
          (hup_iff eMin (a' i) (a' j) w heMin.2).mp (hw (.lt eMin) heMin.1)
        have hmid :
            b1 i + b2 j = (boundVal eMax (a' i) (a' j) + boundVal eMin (a' i) (a' j)) / 2 := by
          dsimp only [b1, b2]
          rw [← hbound_split eMax, ← hbound_split eMin]
          ring
        refine ⟨hcheck_conj (a' i) (a' j) w (b1 i + b2 j) hw ?_ ?_, hne⟩
        · intro e he
          have hle := hmax_spec (φ₂ i) (φ₂ j) hij2 e he
          rw [hmid]; linarith
        · intro e he
          have hle := hmin_spec i j hij e he
          rw [hmid]; linarith
      · -- Case 3: Lower bounds only — choose `eMax + 1`
        push Not at hup_ne
        let a' : ℕ → Fin d → K := fun i => a (φ₁ i)
        refine ⟨fun i => (a' i, b1Term eMax (a' i), b2Term eMax (a' i) + 1),
          fun i j h => hφ₁_mono.injective (ha_inj (congrArg Prod.fst h)), fun i j hij => ?_⟩
        have hij1 : φ₁ i < φ₁ j := hφ₁_mono hij
        have hne : a' i ≠ a' j := fun h => ne_of_lt hij1 (ha_inj h)
        obtain ⟨w, hw⟩ := ha_edge hij1
        refine ⟨hcheck_conj (a' i) (a' j) w _ hw ?_ ?_, hne⟩
        · intro e he
          have hle := hmax_spec i j hij e he
          have hsp := hbound_split eMax (a' i) (a' j)
          linarith
        · intro e he; rw [hup_ne] at he; simp at he
    · push Not at hlo_ne
      by_cases hup_ne : upper ≠ []
      · -- Case 4: Upper bounds only — choose `eMin - 1`
        let colMin : ℕ → ℕ → Fin upper.length := fun i j =>
          Classical.choose (exists_min_fin hup_ne fun k =>
            boundVal (upper[k.val]'k.isLt) (a i) (a j))
        obtain ⟨kMin, φ₁, hφ₁_mono, hkMin⟩ := ramsey_subseq colMin
        let eMin : LinExpr := upper[kMin.val]'kMin.isLt
        have hmin_spec : ∀ i j, i < j → ∀ e ∈ upper,
            boundVal eMin (a (φ₁ i)) (a (φ₁ j)) ≤ boundVal e (a (φ₁ i)) (a (φ₁ j)) := by
          intro i j hij e he
          rw [List.mem_iff_getElem] at he
          obtain ⟨idx, hidx, rfl⟩ := he
          have hspec := Classical.choose_spec
            (exists_min_fin hup_ne fun k =>
              boundVal (upper[k.val]'k.isLt) (a (φ₁ i)) (a (φ₁ j)))
          have hk := hkMin hij
          dsimp only [colMin] at hk
          have hle := hspec ⟨idx, hidx⟩
          rw [hk] at hle
          exact hle
        let a' : ℕ → Fin d → K := fun i => a (φ₁ i)
        refine ⟨fun i => (a' i, b1Term eMin (a' i), b2Term eMin (a' i) - 1),
          fun i j h => hφ₁_mono.injective (ha_inj (congrArg Prod.fst h)), fun i j hij => ?_⟩
        have hij1 : φ₁ i < φ₁ j := hφ₁_mono hij
        have hne : a' i ≠ a' j := fun h => ne_of_lt hij1 (ha_inj h)
        obtain ⟨w, hw⟩ := ha_edge hij1
        refine ⟨hcheck_conj (a' i) (a' j) w _ hw ?_ ?_, hne⟩
        · intro e he; rw [hlo_ne] at he; simp at he
        · intro e he
          have hle := hmin_spec i j hij e he
          have hsp := hbound_split eMin (a' i) (a' j)
          linarith
      · -- Case 5: No constraints mentioning `w` — choose `0 + 0`
        push Not at hup_ne
        refine ⟨fun i => (a i, 0, 0), fun i j h => ha_inj (congrArg Prod.fst h),
          fun i j hij => ?_⟩
        obtain ⟨w, hw⟩ := ha_edge hij
        refine ⟨hcheck_conj (a i) (a j) w (0 + 0) hw ?_ ?_, fun h => ne_of_lt hij (ha_inj h)⟩
        · intro e he; rw [hlo_ne] at he; simp at he
        · intro e he; rw [hup_ne] at he; simp at he

/-- **Lemma `lem:qe-real-single`** (`main.tex:979-987`):
For any first-order (in particular, existential) LRA formula `φ(x, y, w, z)` over any linearly
ordered field `K` (`ℝ` or `ℚ`), eliminating a single existential variable `w` under a Ramsey
quantifier by splitting `w = v₁ + w₂` is equivalent. -/
theorem ramsey_exists_real_single {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d m : ℕ} (φ : FOFormula LinAtom) (z : Fin m → K) :
    HasInfiniteClique (fun x y : Fin d → K =>
      ∃ w : K, φ.eval LinAtom.eval (extend4 x y z (fun _ : Fin 1 => w))) ↔
    HasInfiniteClique (fun p q : (Fin d → K) × K × K =>
      φ.eval LinAtom.eval (extend4 p.1 q.1 z (fun _ : Fin 1 => p.2.1 + q.2.2)) ∧ p.1 ≠ q.1) := by
  constructor
  · intro hcl
    let θ := RealQE.elimQuantifiers φ
    have hθ : ∀ val : ℕ → K, θ.eval (LinAtom.eval val) ↔ φ.eval LinAtom.eval val := fun val =>
      RealQE.eval_elimQuantifiers_iff val φ
    let dnf := RealQE.toDNF true θ
    have hdnf : ∀ val : ℕ → K, (∃ c ∈ dnf, ∀ a ∈ c, a.eval val) ↔ φ.eval LinAtom.eval val := by
      intro val
      rw [← hθ val]
      simpa [dnf] using RealQE.eval_toDNF val true θ
    have hcl_dnf : HasInfiniteClique fun x y : Fin d → K =>
        ∃ idx : Fin dnf.length, ∃ w : K,
          ∀ a ∈ dnf[idx.val]'idx.isLt, a.eval (extend4 x y z (fun _ : Fin 1 => w)) := by
      refine hcl.mono fun x y ⟨w, hw⟩ => ?_
      obtain ⟨c, hc, hceval⟩ := (hdnf _).mpr hw
      rw [List.mem_iff_getElem] at hc
      obtain ⟨idx, hidx, rfl⟩ := hc
      exact ⟨⟨idx, hidx⟩, w, hceval⟩
    obtain ⟨idx, hcl_c⟩ := (hasInfiniteClique_exists_iff _).mp hcl_dnf
    have hres := ramsey_exists_lra_conj z (dnf[idx.val]'idx.isLt) hcl_c
    refine hres.mono fun p q ⟨hconj, hne⟩ => ?_
    exact ⟨(hdnf _).mp ⟨dnf[idx.val]'idx.isLt, List.getElem_mem idx.isLt, hconj⟩, hne⟩
  · rintro ⟨seq, _, hseq_edge⟩
    refine ⟨fun i => (seq i).1, ?_, fun i j hij => ⟨(seq i).2.1 + (seq j).2.2,
      (hseq_edge hij).1⟩⟩
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hseq_edge hlt).2 heq
    · exact (hseq_edge hgt).2 heq.symm

/-- **Theorem `thm:qe-real`** (`main.tex:971-976`):
For any first-order (in particular, existential) LRA formula `φ(x, y, w, z)` over any linearly
ordered field `K` (`ℝ` or `ℚ`) with `w : Fin n → K`, eliminating `∃ w` under a Ramsey quantifier
by splitting `w = v₁ + w₂` is equivalent. -/
theorem ramsey_exists_real {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d m n : ℕ} (φ : FOFormula LinAtom) (z : Fin m → K) :
    HasInfiniteClique (fun x y : Fin d → K =>
      ∃ w : Fin n → K, φ.eval LinAtom.eval (extend4 x y z w)) ↔
    HasInfiniteClique (fun p q : (Fin d → K) × (Fin n → K) × (Fin n → K) =>
      φ.eval LinAtom.eval (extend4 p.1 q.1 z (p.2.1 + q.2.2)) ∧ p.1 ≠ q.1) := by
  induction n generalizing d φ with
  | zero =>
    constructor
    · rintro ⟨a, ha_inj, ha_edge⟩
      refine ⟨fun i => (a i, Fin.elim0, Fin.elim0), fun i j h => ha_inj (congrArg Prod.fst h),
        fun i j hij => ?_⟩
      obtain ⟨w, hw⟩ := ha_edge hij
      have hw0 : Fin.elim0 + Fin.elim0 = w := by funext k; exact Fin.elim0 k
      rw [hw0]
      exact ⟨hw, fun h => ne_of_lt hij (ha_inj h)⟩
    · rintro ⟨seq, _, hseq_edge⟩
      refine ⟨fun i => (seq i).1, ?_, fun i j hij => ⟨_, (hseq_edge hij).1⟩⟩
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm
  | succ k ih =>
    constructor
    · intro hcl
      let θ := RealQE.elimQuantifiers φ
      have hθ : ∀ val : ℕ → K, θ.eval (LinAtom.eval val) ↔ φ.eval LinAtom.eval val := fun val =>
        RealQE.eval_elimQuantifiers_iff val φ
      let rot : ℕ → ℕ := fun i =>
        if i < 2 * d + m then i
        else if i < 2 * d + m + k then i + 1
        else if i = 2 * d + m + k then 2 * d + m
        else i
      let φ₁ : FOFormula LinAtom :=
        FOFormula.exRange (2 * d + m + 1) k (.qf (θ.map (LinAtom.rename rot)))
      have hφ₁_eval : ∀ (x y : Fin d → K) (wLast : K),
          φ₁.eval LinAtom.eval (extend4 x y z (fun _ : Fin 1 => wLast)) ↔
            ∃ wInit : Fin k → K,
              φ.eval LinAtom.eval (extend4 x y z (Fin.snoc wInit wLast)) := by
        intro x y wLast
        simp only [φ₁, FOFormula.eval_exRange, FOFormula.eval_qf,             BoolFormula.eval_map]
        have hfun : ∀ wInit : Fin k → K,
            (fun i => (if h : 2 * d + m + 1 ≤ rot i ∧ rot i < 2 * d + m + 1 + k then
              wInit ⟨rot i - (2 * d + m + 1), by omega⟩
              else extend4 x y z (fun _ : Fin 1 => wLast) (rot i))) =
            extend4 x y z (Fin.snoc wInit wLast) := by
          intro wInit
          funext i
          simp only [rot]
          by_cases h1 : i < d
          · have hlt : i < 2 * d + m := by omega
            have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
            simp [hlt, hnot, extend4_x _ _ _ _ h1]
          · by_cases h2 : i - d < d
            · have hlt : i < 2 * d + m := by omega
              have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
              have hi : d + (i - d) = i := by omega
              simp only [hlt, hnot, ↓reduceIte, ↓reduceDIte]
              conv_lhs => rw [← hi]
              conv_rhs => rw [← hi]
              rw [extend4_y _ _ _ _ h2, extend4_y _ _ _ _ h2]
            · by_cases h3 : i - 2 * d < m
              · have hlt : i < 2 * d + m := by omega
                have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
                have hi : 2 * d + (i - 2 * d) = i := by omega
                simp only [hlt, hnot, ↓reduceIte, ↓reduceDIte]
                conv_lhs => rw [← hi]
                conv_rhs => rw [← hi]
                rw [extend4_z _ _ _ _ h3, extend4_z _ _ _ _ h3]
              · by_cases h4 : i - (2 * d + m) < k
                · have hlt1 : ¬i < 2 * d + m := by omega
                  have hlt2 : i < 2 * d + m + k := by omega
                  have hrng : 2 * d + m + 1 ≤ i + 1 ∧ i + 1 < 2 * d + m + 1 + k := by omega
                  have hi : 2 * d + m + (i - (2 * d + m)) = i := by omega
                  simp only [hlt1, hlt2, ↓reduceIte]
                  rw [dite_eq_left_of_eq_true (eq_true hrng)]
                  conv_rhs => rw [← hi]
                  rw [extend4_w _ _ _ _ (by omega : i - (2 * d + m) < k + 1)]
                  have hidx : (⟨i - (2 * d + m), by omega⟩ : Fin (k + 1)) =
                      (⟨i - (2 * d + m), h4⟩ : Fin k).castSucc := rfl
                  rw [hidx, Fin.snoc_castSucc]
                  congr 1; ext; dsimp; omega
                · by_cases h5 : i = 2 * d + m + k
                  · subst h5
                    have hlt1 : ¬2 * d + m + k < 2 * d + m := by omega
                    have hlt2 : ¬2 * d + m + k < 2 * d + m + k := by omega
                    have hnot : ¬(2 * d + m + 1 ≤ 2 * d + m ∧ 2 * d + m < 2 * d + m + 1 + k) := by
                      omega
                    simp only [hlt1, hlt2, hnot, ↓reduceIte, ↓reduceDIte]
                    rw [extend4_w _ _ _ _ (by omega : k < k + 1)]
                    have h0 : 2 * d + m + 0 = 2 * d + m := by omega
                    conv_lhs => rw [← h0]
                    rw [extend4_w _ _ _ _ (by omega : 0 < 1)]
                    have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
                    rw [hlast, Fin.snoc_last]
                  · have hlt1 : ¬i < 2 * d + m := by omega
                    have hlt2 : ¬i < 2 * d + m + k := by omega
                    have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
                    simp only [hlt1, hlt2, h5, hnot, ↓reduceIte, ↓reduceDIte]
                    rw [extend4_ge _ _ _ _ (by omega), extend4_ge _ _ _ _ (by omega)]
        have hcomp : ∀ wInit : Fin k → K,
            (LinAtom.eval (fun i =>
              if h : 2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k then
                wInit ⟨i - (2 * d + m + 1), by omega⟩
              else extend4 x y z (fun _ : Fin 1 => wLast) i) ∘ LinAtom.rename rot) =
            LinAtom.eval (extend4 x y z (Fin.snoc wInit wLast)) := fun wInit => by
          funext atom
          simp only [Function.comp_apply, LinAtom.eval_rename]
          exact congrArg (fun f => atom.eval f) (hfun wInit)
        constructor <;> rintro ⟨wInit, hw⟩ <;> refine ⟨wInit, ?_⟩
        · rw [← hθ, ← hcomp wInit]; exact hw
        · rw [← hθ] at hw; rw [hcomp wInit]; exact hw
      have hcl₁ : HasInfiniteClique (fun x y : Fin d → K =>
          ∃ wLast : K, φ₁.eval LinAtom.eval (extend4 x y z (fun _ : Fin 1 => wLast))) := by
        obtain ⟨a, ha_inj, ha_edge⟩ := hcl
        refine ⟨a, ha_inj, fun i j hij => ?_⟩
        obtain ⟨w, hw⟩ := ha_edge hij
        refine ⟨w (Fin.last k), (hφ₁_eval _ _ _).mpr ⟨Fin.init w, ?_⟩⟩
        rwa [Fin.snoc_init_self]
      obtain ⟨seq1, hseq1_inj, hseq1_edge⟩ := (ramsey_exists_real_single φ₁ z).mp hcl₁
      let pack : (Fin d → K) × K × K → (Fin (d + 2) → K) := fun p i =>
        if h : i.val < d then p.1 ⟨i.val, h⟩
        else if i.val = d then p.2.1
        else p.2.2
      let σ : ℕ → LinExpr := fun i =>
        if i < d then .var i
        else if i < 2 * d then .var ((d + 2) + (i - d))
        else if i < 2 * d + m then .var (2 * (d + 2) + (i - 2 * d))
        else if i < 2 * d + m + k then .var (2 * (d + 2) + m + (i - (2 * d + m)))
        else if i = 2 * d + m + k then (LinExpr.var d).add (LinExpr.var ((d + 2) + (d + 1)))
        else .ofConst 0
      let neqXY : BoolFormula LinAtom :=
        BoolFormula.disjList ((List.finRange d).map fun i =>
          .not (.atom (.eq ((LinExpr.var i.val).sub (.var ((d + 2) + i.val))))))
      let φ₂ : FOFormula LinAtom :=
        .qf (.and (θ.map (LinAtom.substAll σ)) neqXY)
      have hφ₂_eval : ∀ (x' y' : Fin (d + 2) → K) (wInit : Fin k → K),
          φ₂.eval LinAtom.eval (extend4 x' y' z wInit) ↔
            φ.eval LinAtom.eval (extend4 (fun i : Fin d => x' ⟨i.val, by omega⟩)
              (fun i : Fin d => y' ⟨i.val, by omega⟩) z
              (Fin.snoc wInit (x' ⟨d, by omega⟩ + y' ⟨d + 1, by omega⟩))) ∧
              (fun i : Fin d => x' ⟨i.val, by omega⟩) ≠
                (fun i : Fin d => y' ⟨i.val, by omega⟩) := by
        intro x' y' wInit
        simp only [φ₂, FOFormula.eval_qf,             BoolFormula.eval_and,
          BoolFormula.eval_map, ← hθ]
        refine and_congr ?_ ?_
        · have hsub : (fun v => (σ v).eval (extend4 x' y' z wInit)) =
              extend4 (fun i : Fin d => x' ⟨i.val, by omega⟩)
                (fun i : Fin d => y' ⟨i.val, by omega⟩) z
                (Fin.snoc wInit (x' ⟨d, by omega⟩ + y' ⟨d + 1, by omega⟩)) := by
            funext i
            simp only [σ]
            by_cases h1 : i < d
            · simp [h1, extend4_x _ _ _ _ (by omega : i < d + 2)]
            · by_cases h2 : i < 2 * d
              · have h2' : i - d < d := by omega
                have hi : d + (i - d) = i := by omega
                simp only [h1, h2, ↓reduceIte, LinExpr.eval_var]
                rw [extend4_y _ _ _ _ (by omega : i - d < d + 2)]
                conv_rhs => rw [← hi]
                rw [extend4_y _ _ _ _ h2']
              · by_cases h3 : i < 2 * d + m
                · have h3' : i - 2 * d < m := by omega
                  have hi : 2 * d + (i - 2 * d) = i := by omega
                  simp only [h1, h2, h3, ↓reduceIte, LinExpr.eval_var]
                  rw [extend4_z _ _ _ _ h3']
                  conv_rhs => rw [← hi]
                  rw [extend4_z _ _ _ _ h3']
                · by_cases h4 : i < 2 * d + m + k
                  · have h4' : i - (2 * d + m) < k := by omega
                    have hi : 2 * d + m + (i - (2 * d + m)) = i := by omega
                    simp only [h1, h2, h3, h4, ↓reduceIte, LinExpr.eval_var]
                    rw [extend4_w _ _ _ _ h4']
                    conv_rhs => rw [← hi]
                    rw [extend4_w _ _ _ _ (by omega : i - (2 * d + m) < k + 1)]
                    have hidx : (⟨i - (2 * d + m), by omega⟩ : Fin (k + 1)) =
                        (⟨i - (2 * d + m), h4'⟩ : Fin k).castSucc := rfl
                    rw [hidx, Fin.snoc_castSucc]
                  · by_cases h5 : i = 2 * d + m + k
                    · subst h5
                      simp only [h1, h2, h3, h4, ↓reduceIte, LinExpr.eval_add, LinExpr.eval_var]
                      rw [extend4_x _ _ _ _ (by omega : d < d + 2),
                        extend4_y _ _ _ _ (by omega : d + 1 < d + 2),
                        extend4_w _ _ _ _ (by omega : k < k + 1)]
                      have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
                      rw [hlast, Fin.snoc_last]
                    · simp only [h1, h2, h3, h4, h5, ↓reduceIte, LinExpr.eval_ofConst,
                      Int.cast_zero]
                      rw [extend4_ge _ _ _ _ (by omega)]
          have hcomp : (LinAtom.eval (extend4 x' y' z wInit) ∘ LinAtom.substAll σ) =
              LinAtom.eval (extend4 (fun i : Fin d => x' ⟨i.val, by omega⟩)
                (fun i : Fin d => y' ⟨i.val, by omega⟩) z
                (Fin.snoc wInit (x' ⟨d, by omega⟩ + y' ⟨d + 1, by omega⟩))) := by
            funext atom
            simp only [Function.comp_apply, LinAtom.eval_substAll, hsub]
          rw [hcomp]
        · simp only [neqXY, BoolFormula.eval_disjList, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, hi⟩ heq
            simp only [BoolFormula.eval_atom,               BoolFormula.eval_not,
              LinAtom.eval_eq, LinExpr.eval_sub, LinExpr.eval_var,
              extend4_x _ _ _ _ (by omega : i.val < d + 2),
              extend4_y _ _ _ _ (by omega : i.val < d + 2), sub_eq_zero] at hi
            exact hi (congrFun heq i)
          · intro hne
            have hex : ∃ i : Fin d, x' ⟨i.val, by omega⟩ ≠ y' ⟨i.val, by omega⟩ := by
              by_contra hall
              push Not at hall
              exact hne (funext hall)
            obtain ⟨i, hi⟩ := hex
            refine ⟨_, ⟨i, rfl⟩, ?_⟩
            simp [LinExpr.eval_sub, LinExpr.eval_var,
              extend4_x _ _ _ _ (by omega : i.val < d + 2),
              extend4_y _ _ _ _ (by omega : i.val < d + 2), sub_eq_zero, hi]
      have hcl₂ : HasInfiniteClique (fun x' y' : Fin (d + 2) → K =>
          ∃ wInit : Fin k → K, φ₂.eval LinAtom.eval (extend4 x' y' z wInit)) := by
        refine ⟨fun i => pack (seq1 i), ?_, fun i j hij => ?_⟩
        · intro i j heq
          apply hseq1_inj
          ext1
          · funext l
            have h := congrFun heq ⟨l.val, by omega⟩
            simpa [pack, l.isLt] using h
          · ext1
            · have h := congrFun heq ⟨d, by omega⟩
              simpa [pack] using h
            · have h := congrFun heq ⟨d + 1, by omega⟩
              simpa [pack] using h
        · obtain ⟨hφ₁_ij, hne_ij⟩ := hseq1_edge hij
          obtain ⟨wInit, hwInit⟩ := (hφ₁_eval _ _ _).mp hφ₁_ij
          refine ⟨wInit, (hφ₂_eval _ _ _).mpr ?_⟩
          have hp1 : (fun l : Fin d => pack (seq1 i) ⟨l.val, by omega⟩) = (seq1 i).1 := by
            funext l; simp [pack, l.isLt]
          have hp2 : (fun l : Fin d => pack (seq1 j) ⟨l.val, by omega⟩) = (seq1 j).1 := by
            funext l; simp [pack, l.isLt]
          have hpd1 : pack (seq1 i) ⟨d, by omega⟩ = (seq1 i).2.1 := by simp [pack]
          have hpd2 : pack (seq1 j) ⟨d + 1, by omega⟩ = (seq1 j).2.2 := by simp [pack]
          dsimp only
          rw [hp1, hp2, hpd1, hpd2]
          exact ⟨hwInit, hne_ij⟩
      obtain ⟨seq2, _, hseq2_edge⟩ := (ih φ₂).mp hcl₂
      let unpack : (Fin (d + 2) → K) × (Fin k → K) × (Fin k → K) →
          (Fin d → K) × (Fin (k + 1) → K) × (Fin (k + 1) → K) := fun p =>
        (fun i => p.1 ⟨i.val, by omega⟩,
         Fin.snoc (α := fun _ => K) p.2.1 (p.1 ⟨d, by omega⟩),
         Fin.snoc (α := fun _ => K) p.2.2 (p.1 ⟨d + 1, by omega⟩))
      refine ⟨fun i => unpack (seq2 i), ?_, fun i j hij => ?_⟩
      · intro i j heq
        have h1 : (unpack (seq2 i)).1 = (unpack (seq2 j)).1 := congrArg Prod.fst heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ((hφ₂_eval _ _ _).mp (hseq2_edge hlt).1).2 h1
        · exact ((hφ₂_eval _ _ _).mp (hseq2_edge hgt).1).2 h1.symm
      · obtain ⟨hφ₂_ij, _⟩ := hseq2_edge hij
        obtain ⟨hφ_ij, hne_ij⟩ := (hφ₂_eval _ _ _).mp hφ₂_ij
        refine ⟨?_, hne_ij⟩
        have hsnoc_add :
            Fin.snoc (α := fun _ => K) (seq2 i).2.1 ((seq2 i).1 ⟨d, by omega⟩) +
            Fin.snoc (α := fun _ => K) (seq2 j).2.2 ((seq2 j).1 ⟨d + 1, by omega⟩) =
            Fin.snoc (α := fun _ => K) ((seq2 i).2.1 + (seq2 j).2.2)
              ((seq2 i).1 ⟨d, by omega⟩ + (seq2 j).1 ⟨d + 1, by omega⟩) := by
          funext l
          refine Fin.lastCases ?_ (fun r => ?_) l <;> simp
        simpa only [unpack, hsnoc_add] using hφ_ij
    · rintro ⟨seq, _, hseq_edge⟩
      refine ⟨fun i => (seq i).1, ?_, fun i j hij => ⟨(seq i).2.1 + (seq j).2.2,
        (hseq_edge hij).1⟩⟩
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm

/-- Specialization of **Theorem `thm:qe-real`** (`main.tex:971-976`) to `RamseyLinInput` over
any linearly ordered field `K` (`ℝ` or `ℚ`). -/
theorem ramsey_exists_real_ex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (inp : RamseyLinInput) (z : Fin inp.numFree → K) :
    inp.Holds K z ↔
    HasInfiniteClique (fun p q : (Fin inp.dim → K) × (Fin inp.numBound → K) ×
        (Fin inp.numBound → K) =>
      inp.body.eval (LinAtom.eval (extend4 p.1 q.1 z (p.2.1 + q.2.2))) ∧ p.1 ≠ q.1) := by
  have h := ramsey_exists_real (K := K) (d := inp.dim) (m := inp.numFree) (n := inp.numBound)
    (.qf inp.body) z
  simpa only [RamseyLinInput.holds_iff, FOFormula.eval_qf] using h

end Papers.arxiv_2311_04031
