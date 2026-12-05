module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueliang Li, Yuan Si, "Rainbow and
   Gallai-Rado numbers involving binary function equations", arXiv:2311.11005,
   https://arxiv.org/abs/2311.11005. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11005.RadoDefs
public import Papers.arxiv_2311_11005.ColoredStructure

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Rainbow Numbers of Binary Function Equations and Monochromatic Parameters

Section 3 of Li and Si (`arXiv:2311.11005`, `main.tex:213-321`): Algorithm 1, repaired
`rb([n], y = ax + b)` (with `(a, b) = (1, 0)` disproof), `IsMonoParam`, and Algorithm 2.

## Main declarations

- `Alg1State`, `alg1ColorCount`, `alg1Coloring`, `alg1ColorCount_eq`: Algorithm 1 invariants.
- `rainbowNumber_linearBinEq`, `not_hasRainbowNumber_linearBinEq_one_zero`,
  `thm_rainbowNumber_linearBinEq_literal_false`: `rb([n], y = ax + b)` & `(1, 0)` disproof.
- `IsMonoParam`, `isMonoParam_linearBinFun`, `rainbowNumber_eq_of_isMonoParam`: monochromatic
  parameter and `rb([n], y = f(x)) = n - μ + 1`.
- `Alg2State`, `alg2Param`, `alg2Param_isMonoParam`, `alg2ParamFromTwo`,
  `rainbowNumber_eq_sub_alg2Param`, `rainbowNumber_eq_sub_alg2ParamFromTwo`: Algorithm 2.

## Source correspondence & errata (`main.tex`)

`\label{Thm-Rainbow number y=ax+b}` (`214-260`), `\label{Algorithm 1}` (`223-240`),
`\label{Def-monochromatic parameter}` (`265-267`), `\label{Ex-monochromatic parameter}` (`271-276`),
Observation (`280-285`), `\label{Algorithm 2}` (`289-315`), Remark (`317-321`). At `(a, b) = (1, 0)`
(`y = x`), `rb([n], y = x)` and `μ` fail to exist; stated formulas hold for `2 ≤ a + b`.
-/

public section

namespace Papers.arxiv_2311_11005

/-! ### 1. Algorithm 1 and Rainbow Number of `y = ax + b` -/

/-- State maintained by Algorithm 1: orbit-head representatives `S` and color map `col`. -/
@[ext] structure Alg1State : Type where
  /-- Orbit-head representatives discovered so far. -/
  S : Finset ℕ+
  /-- Color assigned to each positive integer. -/
  col : ℕ+ → ℕ

/-- One step of Algorithm 1 at `t : ℕ+`. -/
noncomputable def alg1Step (a : ℕ+) (b : ℕ) (st : Alg1State) (t : ℕ+) : Alg1State := by
  classical exact if h : ∃ lam ∈ st.S, t ∈ lambdaClassInf (linearBinFun a b) lam then
    { S := st.S, col := fun u ↦ if u = t then st.col (Classical.choose h) else st.col u }
  else { S := insert t st.S, col := fun u ↦ if u = t then st.S.card else st.col u }

/-- Definitional unfolding of `alg1Step`. -/
theorem alg1Step_def (a : ℕ+) (b : ℕ) (st : Alg1State) (t : ℕ+) : alg1Step a b st t = by
    classical exact if h : ∃ lam ∈ st.S, t ∈ lambdaClassInf (linearBinFun a b) lam then
      { S := st.S, col := fun u ↦ if u = t then st.col (Classical.choose h) else st.col u }
    else { S := insert t st.S, col := fun u ↦ if u = t then st.S.card else st.col u } := by rfl

/-- Iterative loop of Algorithm 1 from `t` up to `n`. -/
noncomputable def alg1Loop (a : ℕ+) (b n t : ℕ) (st : Alg1State) : Alg1State :=
  if ht : 1 ≤ t ∧ t ≤ n then alg1Loop a b n (t + 1) (alg1Step a b st ⟨t, ht.1⟩) else st
termination_by n + 1 - t
decreasing_by omega

/-- Final state returned by Algorithm 1 on input `(a, b, n)`. -/
noncomputable def alg1FinalState (a : ℕ+) (b n : ℕ) : Alg1State :=
  alg1Loop a b n 1 ⟨∅, fun _ ↦ 0⟩

/-- Definitional unfolding of `alg1FinalState`. -/
theorem alg1FinalState_def (a : ℕ+) (b n : ℕ) :
    alg1FinalState a b n = alg1Loop a b n 1 ⟨∅, fun _ ↦ 0⟩ := by rfl

/-- Number of colors used by Algorithm 1 on `[n]` for `y = ax + b`. -/
noncomputable def alg1ColorCount (a : ℕ+) (b n : ℕ) : ℕ := (alg1FinalState a b n).S.card

/-- Definitional unfolding of `alg1ColorCount`. -/
theorem alg1ColorCount_def (a : ℕ+) (b n : ℕ) :
    alg1ColorCount a b n = (alg1FinalState a b n).S.card := by rfl

private def Alg1Inv (a : ℕ+) (b t : ℕ) (st : Alg1State) : Prop :=
  (∀ lam ∈ st.S, (lam : ℕ) < t) ∧ (∀ lam ∈ st.S, st.col lam < st.S.card) ∧
    (∀ l₁ ∈ st.S, ∀ l₂ ∈ st.S, l₁ ≠ l₂ → st.col l₁ ≠ st.col l₂ ∧
      Disjoint (lambdaClassInf (linearBinFun a b) l₁) (lambdaClassInf (linearBinFun a b) l₂)) ∧
    (∀ u : ℕ+, (u : ℕ) < t → ∃ lam ∈ st.S,
      u ∈ lambdaClassInf (linearBinFun a b) lam ∧ st.col u = st.col lam) ∧
    (∀ u : ℕ+, (u : ℕ) < t → (u ∈ st.S ↔ ∀ z : ℕ+, z < u → linearBinFun a b z ≠ u))

private lemma alg1Step_inv (a : ℕ+) (b : ℕ) (tp : ℕ+) (st : Alg1State)
    (hinv : Alg1Inv a b (tp : ℕ) st) : Alg1Inv a b ((tp : ℕ) + 1) (alg1Step a b st tp) := by
  classical
  rcases hinv with ⟨hbound, hcol_lt, hpair, hcover, hhead⟩
  have hf := strictMono_linearBinFun a b
  have htp_not : tp ∉ st.S := fun h ↦ (hbound tp h).false
  have hu_lt : ∀ {u : ℕ+}, (u : ℕ) < (tp : ℕ) + 1 → u ≠ tp → (u : ℕ) < (tp : ℕ) :=
    fun {u} hu hne ↦ by have : (u : ℕ) ≠ (tp : ℕ) := fun h ↦ hne (PNat.eq h); omega
  have hite {u : ℕ+} {c : ℕ} (hut : u ≠ tp) :
      (if u = tp then c else st.col u) = st.col u := ite_eq_right_iff.mpr fun h ↦ absurd h hut
  have hunchg (c : ℕ) : ∀ lam ∈ st.S, (if lam = tp then c else st.col lam) = st.col lam :=
    fun lam hlam ↦ hite fun heq ↦ absurd (heq ▸ hlam) htp_not
  have hmem_iff : (∃ lam ∈ st.S, tp ∈ lambdaClassInf (linearBinFun a b) lam) ↔
      ∃ z : ℕ+, z < tp ∧ linearBinFun a b z = tp := ⟨fun ⟨lam, hlam, hm⟩ ↦ by
    rcases mem_lambdaClassInf_iff.mp hm with ⟨_ | k, hi⟩
    · exact absurd (by simpa using hi ▸ hlam) htp_not
    · have hfz : linearBinFun a b ((linearBinFun a b)^[k] lam) = tp :=
        (Function.iterate_succ_apply' (linearBinFun a b) k lam).symm ▸ hi.symm
      rcases lt_or_eq_of_le (hfz ▸ self_le_of_strictMono_pnat hf _) with hlt | heq
      · exact ⟨_, hlt, hfz⟩
      · have hfix : lam = linearBinFun a b lam :=
          (hf.injective.iterate k) (by rw [heq, hi, Function.iterate_succ_apply])
        exact absurd
          (by simpa [hi.trans (Function.iterate_fixed hfix.symm (k + 1))] using hlam) htp_not,
    fun ⟨z, hz, hfz⟩ ↦ let ⟨lam, hlam, hzmem, _⟩ := hcover z ((PNat.coe_lt_coe z tp).mpr hz)
      ⟨lam, hlam, hfz ▸ apply_mem_lambdaClassInf hzmem⟩⟩
  by_cases hcond : ∃ lam ∈ st.S, tp ∈ lambdaClassInf (linearBinFun a b) lam <;>
    dsimp only [alg1Step] <;> simp only [hcond, ↓reduceDIte] <;> dsimp only [Alg1Inv]
  · obtain ⟨hlam₀, htp_mem⟩ := Classical.choose_spec hcond
    refine ⟨fun lam hlam ↦ Nat.lt_succ_of_lt (hbound lam hlam),
      fun lam hlam ↦ by rw [hunchg _ lam hlam]; exact hcol_lt lam hlam,
      fun l₁ h₁ l₂ h₂ hne ↦ by rw [hunchg _ l₁ h₁, hunchg _ l₂ h₂]; exact hpair l₁ h₁ l₂ h₂ hne,
      fun u hu ↦ (eq_or_ne u tp).elim (fun h ↦ by rw [h]; exact ⟨_, hlam₀, htp_mem, by simp⟩)
        fun hut ↦ let ⟨lam, hlam, hm, hc⟩ := hcover u (hu_lt hu hut)
        ⟨lam, hlam, hm, by rw [hite hut, hunchg _ lam hlam, hc]⟩,
      fun u hu ↦ (eq_or_ne u tp).elim (fun h ↦ by rw [h]; exact ⟨fun h' ↦ absurd h' htp_not,
        fun hno ↦ let ⟨z, hz, hfz⟩ := hmem_iff.mp hcond; absurd hfz (hno z hz)⟩)
        fun hut ↦ hhead u (hu_lt hu hut)⟩
  · have hcard : (insert tp st.S).card = st.S.card + 1 := Finset.card_insert_of_notMem htp_not
    have hdisj : ∀ lam ∈ st.S, Disjoint (lambdaClassInf (linearBinFun a b) lam)
        (lambdaClassInf (linearBinFun a b) tp) := fun lam hlam ↦ Set.disjoint_left.mpr
      fun w hw₁ hw₂ ↦ hcond ⟨lam, hlam, mem_lambdaClassInf_of_common_strictMono hf hw₁ hw₂
        (le_of_lt ((PNat.coe_lt_coe lam tp).mp (hbound lam hlam)))⟩
    refine ⟨fun lam hlam ↦ (Finset.mem_insert.mp hlam).elim (fun e ↦ e ▸ Nat.lt_succ_self _)
        (fun hs ↦ Nat.lt_succ_of_lt (hbound lam hs)),
      fun lam hlam ↦ (Finset.mem_insert.mp hlam).elim (fun e ↦ by simp [e, hcard])
        fun hs ↦ by rw [hcard, hunchg _ lam hs]; exact Nat.lt_succ_of_lt (hcol_lt lam hs),
      fun l₁ h₁ l₂ h₂ hne ↦ ?_,
      fun u hu ↦ (eq_or_ne u tp).elim (fun h ↦ by rw [h]; exact ⟨tp,
        Finset.mem_insert_self _ _, self_mem_lambdaClassInf _ _, rfl⟩) fun hut ↦
        let ⟨lam, hlam, hm, hc⟩ := hcover u (hu_lt hu hut)
        ⟨lam, Finset.mem_insert_of_mem hlam, hm, by rw [hite hut, hunchg _ lam hlam, hc]⟩,
      fun u hu ↦ (eq_or_ne u tp).elim (fun h ↦ by rw [h]; exact ⟨fun _ z hz hfz ↦
        hcond (hmem_iff.mpr ⟨z, hz, hfz⟩), fun _ ↦ Finset.mem_insert_self tp st.S⟩) fun hut ↦ by
        rw [Finset.mem_insert, or_iff_right hut]; exact hhead u (hu_lt hu hut)⟩
    rcases Finset.mem_insert.mp h₁ with rfl | h₁S <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂S
    · exact absurd rfl hne
    · simp only [↓reduceIte, hunchg _ l₂ h₂S]; exact ⟨(hcol_lt l₂ h₂S).ne', (hdisj l₂ h₂S).symm⟩
    · simp only [↓reduceIte, hunchg _ l₁ h₁S]; exact ⟨(hcol_lt l₁ h₁S).ne, hdisj l₁ h₁S⟩
    · rw [hunchg _ l₁ h₁S, hunchg _ l₂ h₂S]; exact hpair l₁ h₁S l₂ h₂S hne

private lemma alg1FinalState_inv (a : ℕ+) (b n : ℕ) :
    Alg1Inv a b (n + 1) (alg1FinalState a b n) := by
  have hloop : ∀ k t st, n + 1 - t = k → 1 ≤ t → t ≤ n + 1 →
      Alg1Inv a b t st → Alg1Inv a b (n + 1) (alg1Loop a b n t st) := fun k ↦ by
    induction k with
    | zero => intro t st _ _ _ hinv; obtain rfl : t = n + 1 := by omega
              rw [alg1Loop]; simpa [show ¬(1 ≤ n + 1 ∧ n + 1 ≤ n) by omega] using hinv
    | succ k ih => intro t st _ ht1 _ hinv; rw [alg1Loop]
                   simp only [show 1 ≤ t ∧ t ≤ n from ⟨ht1, by omega⟩]
                   exact ih (t + 1) _ (by omega) (by omega) (by omega)
                     (alg1Step_inv a b ⟨t, ht1⟩ st hinv)
  rw [alg1FinalState_def]; exact hloop n 1 ⟨∅, fun _ ↦ 0⟩ (by omega) le_rfl (by omega)
    ⟨by simp, by simp, by simp, fun u _ ↦ by have := u.pos; omega,
      fun u _ ↦ by have := u.pos; omega⟩

/-- Every `x : IccOne n` receives a color index strictly smaller than `alg1ColorCount a b n`. -/
theorem alg1FinalState_col_lt (a : ℕ+) (b n : ℕ) (x : IccOne n) :
    (alg1FinalState a b n).col x.val < alg1ColorCount a b n := by
  rw [alg1ColorCount_def]; have hinv := alg1FinalState_inv a b n
  obtain ⟨lam, hlam, _, hcol⟩ := hinv.2.2.2.1 x.val (Nat.lt_succ_of_le x.le)
  exact hcol ▸ hinv.2.1 lam hlam

/-- The coloring of `[n]` produced by Algorithm 1 for `y = ax + b`. -/
noncomputable def alg1Coloring (a : ℕ+) (b n : ℕ) (x : IccOne n) : Fin (alg1ColorCount a b n) :=
  ⟨(alg1FinalState a b n).col x.val, alg1FinalState_col_lt a b n x⟩

@[simp, grind =] theorem alg1Coloring_apply (a : ℕ+) (b n : ℕ) (x : IccOne n) :
    (alg1Coloring a b n x : ℕ) = (alg1FinalState a b n).col x.val := by rfl

/-- The coloring produced by Algorithm 1 is surjective onto `Fin (alg1ColorCount a b n)`. -/
theorem alg1Coloring_surjective (a : ℕ+) (b n : ℕ) :
    Function.Surjective (alg1Coloring a b n) := by
  have hinv := alg1FinalState_inv a b n
  let g : (alg1FinalState a b n).S → Fin (alg1ColorCount a b n) := fun lam ↦
    alg1Coloring a b n ⟨lam.1, Nat.lt_succ_iff.mp (hinv.1 lam.1 lam.2)⟩
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun l₁ l₂ h ↦ Subtype.ext <|
    by_contra fun hne ↦ (hinv.2.2.1 l₁.1 l₁.2 l₂.1 l₂.2 hne).1
      (by simpa [g] using congrArg Fin.val h), by simp [alg1ColorCount_def]⟩
  intro c; obtain ⟨lam, rfl⟩ := hbij.surjective c
  exact ⟨⟨lam.1, Nat.lt_succ_iff.mp (hinv.1 lam.1 lam.2)⟩, rfl⟩

/-- The coloring produced by Algorithm 1 satisfies `IsMaxColorStructure (linearBinFun a b) n`. -/
theorem alg1Coloring_isMaxColorStructure (a : ℕ+) (b n : ℕ) :
    IsMaxColorStructure (linearBinFun a b) n (alg1Coloring a b n) := by
  have hinv := alg1FinalState_inv a b n; rw [isMaxColorStructure_iff]
  refine ⟨fun ℓ ↦ isMonoLambdaClass_iff.mpr fun y z hy hz ↦ ?_, fun ℓ₁ ℓ₂ hdisj hcol ↦ ?_⟩
  · have hsame (w : IccOne n) (k : ℕ) (hk : w.val = (linearBinFun a b)^[k] ℓ.val) :
        (alg1FinalState a b n).col w.val = (alg1FinalState a b n).col ℓ.val := by
      obtain ⟨lam₀, hlam₀, hℓm, hℓc⟩ := hinv.2.2.2.1 ℓ.val (Nat.lt_succ_of_le ℓ.le)
      obtain ⟨lamw, hlamw, hwm, hwc⟩ := hinv.2.2.2.1 w.val (Nat.lt_succ_of_le w.le)
      have heq : lamw = lam₀ := by_contra fun hne ↦ Set.disjoint_left.mp
        (hinv.2.2.1 lamw hlamw lam₀ hlam₀ hne).2 hwm
        (hk ▸ lambdaClassInf_subset_of_mem hℓm (mem_lambdaClassInf_iff.mpr ⟨k, rfl⟩))
      rw [hwc, hℓc, heq]
    rcases mem_lambdaClassFin_iff.mp hy with ⟨i, hi⟩
    rcases mem_lambdaClassFin_iff.mp hz with ⟨j, hj⟩
    exact Fin.ext ((hsame y i hi).trans (hsame z j hj).symm)
  · obtain ⟨lam₁, hlam₁, h₁mem, h₁col⟩ := hinv.2.2.2.1 ℓ₁.val (Nat.lt_succ_of_le ℓ₁.le)
    obtain ⟨lam₂, hlam₂, h₂mem, h₂col⟩ := hinv.2.2.2.1 ℓ₂.val (Nat.lt_succ_of_le ℓ₂.le)
    have hlam_eq : lam₁ = lam₂ := by_contra fun hne ↦ (hinv.2.2.1 lam₁ hlam₁ lam₂ hlam₂ hne).1
      (by rw [← h₁col, ← h₂col]; simpa using congrArg Fin.val hcol)
    rcases mem_lambdaClassInf_iff.mp h₁mem with ⟨i, hi⟩
    rcases mem_lambdaClassInf_iff.mp (hlam_eq ▸ h₂mem) with ⟨j, hj⟩
    refine Set.not_disjoint_iff.mpr ((le_total i j).elim
      (fun hij ↦ ⟨ℓ₂, mem_lambdaClassFin_iff.mpr ⟨j - i, by rw [hj, hi,
        ← Function.iterate_add_apply, Nat.sub_add_cancel hij]⟩, self_mem_lambdaClassFin _ ℓ₂⟩)
      (fun hji ↦ ⟨ℓ₁, self_mem_lambdaClassFin _ ℓ₁, mem_lambdaClassFin_iff.mpr ⟨i - j, by
        rw [hi, hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji]⟩⟩)) hdisj

/-- The coloring produced by Algorithm 1 contains no rainbow solution of `y = ax + b`. -/
theorem alg1Coloring_no_rainbowSol (a : ℕ+) (b n : ℕ) :
    ¬ HasRainbowSol n (linearBinEq a b) (alg1Coloring a b n) := by
  rw [show linearBinEq a b = binFunEq (linearBinFun a b) from
      funext fun _ ↦ propext (linearBinEq_iff.trans binFunEq_iff.symm),
    no_rainbowSol_binFunEq_iff_lambdaClassFin (strictMono_linearBinFun a b)]
  exact (isMaxColorStructure_iff.mp (alg1Coloring_isMaxColorStructure a b n)).1

/-- Exact correspondence between `(alg1FinalState a b n).S` and `orbitHeadsFinset`. -/
theorem alg1FinalState_mem_iff_orbitHeadsFinset (a : ℕ+) (b n : ℕ) (u : IccOne n) :
    u.val ∈ (alg1FinalState a b n).S ↔ u ∈ orbitHeadsFinset (linearBinFun a b) n := by
  rw [(alg1FinalState_inv a b n).2.2.2.2 u.val (Nat.lt_succ_of_le u.le),
    mem_orbitHeadsFinset_iff (strictMono_linearBinFun a b),
    orbitHead_eq_self_iff (strictMono_linearBinFun a b)]

/-- For all `a : ℕ+`, `b n : ℕ`, `alg1ColorCount a b n = maxColorCount (linearBinFun a b) n`. -/
theorem alg1ColorCount_eq_maxColorCount (a : ℕ+) (b n : ℕ) :
    alg1ColorCount a b n = maxColorCount (linearBinFun a b) n := by
  have hinv := alg1FinalState_inv a b n
  have himg : (orbitHeadsFinset (linearBinFun a b) n).image IccOne.val =
      (alg1FinalState a b n).S := by
    ext lam; simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (alg1FinalState_mem_iff_orbitHeadsFinset a b n u).mpr hu,
      fun hlam ↦ let hle := Nat.lt_succ_iff.mp (hinv.1 lam hlam)
        ⟨⟨lam, hle⟩, (alg1FinalState_mem_iff_orbitHeadsFinset a b n ⟨lam, hle⟩).mp hlam, rfl⟩⟩
  rw [alg1ColorCount_def, maxColorCount_def, ← himg,
    Finset.card_image_of_injective _ (fun _ _ h ↦ IccOne.ext h)]

/-- Table characterization from `\label{Thm-Rainbow number y=ax+b}`: when `2 ≤ a + b`,
`u` is omitted from `(alg1FinalState a b n).S` iff `u = i * a + b` for `1 ≤ i ≤ (n - b) / a`. -/
theorem alg1FinalState_notMem_iff {a : ℕ+} {b n : ℕ} (hab : 2 ≤ (a : ℕ) + b) (u : IccOne n) :
    u.val ∉ (alg1FinalState a b n).S ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ (n - b) / (a : ℕ) ∧ (u.val : ℕ) = i * (a : ℕ) + b := by
  rw [(alg1FinalState_inv a b n).2.2.2.2 u.val (Nat.lt_succ_of_le u.le)]; push Not; constructor
  · rintro ⟨z, _, hfz⟩
    have hval := congrArg PNat.val hfz.symm; rw [coe_linearBinFun] at hval
    have hle : (z : ℕ) * (a : ℕ) + b ≤ n := by have := u.le; nlinarith
    exact ⟨(z : ℕ), z.pos, (Nat.le_div_iff_mul_le a.pos).mpr (by omega), by linarith⟩
  · rintro ⟨i, hi1, _, hval⟩; let zp : ℕ+ := ⟨i, hi1⟩
    refine ⟨zp, (PNat.coe_lt_coe zp u.val).mp ?_, PNat.eq ?_⟩
    · change i < (u.val : ℕ); have ha : 1 ≤ (a : ℕ) := a.pos; nlinarith
    · rw [coe_linearBinFun]; change (a : ℕ) * i + b = (u.val : ℕ); linarith

/-- Exact color count of Algorithm 1 when `2 ≤ (a : ℕ) + b`. -/
theorem alg1ColorCount_eq {a : ℕ+} {b n : ℕ} (hab : 2 ≤ (a : ℕ) + b) :
    alg1ColorCount a b n = n - (n - b) / (a : ℕ) := by
  rw [alg1ColorCount_eq_maxColorCount, maxColorCount_linearBinFun hab]

/-- **Repaired Theorem `\label{Thm-Rainbow number y=ax+b}`**: for `2 ≤ a + b` and `a + b ≤ n`,
`HasRainbowNumber n (linearBinEq a b)` holds and `rb([n], y = ax + b) = n - ⌊(n - b) / a⌋ + 1`. -/
theorem rainbowNumber_linearBinEq {a : ℕ+} {b n : ℕ} (hab : 2 ≤ (a : ℕ) + b)
    (hn : (a : ℕ) + b ≤ n) :
    HasRainbowNumber n (linearBinEq a b) ∧
      rainbowNumber n (linearBinEq a b) = n - (n - b) / (a : ℕ) + 1 := by
  let k : ℕ := n - (n - b) / (a : ℕ) + 1
  have h1 : 1 ≤ (n - b) / (a : ℕ) := (Nat.le_div_iff_mul_le a.pos).mpr (by omega)
  have hup : HasRainbowNumber n (linearBinEq a b) ∧ rainbowNumber n (linearBinEq a b) ≤ k :=
    rainbowNumber_le_of_forall_hasRainbowSol (by omega) (by dsimp [k]; omega) fun χ hχ ↦
      by_contra fun hno ↦ by
        have hle := card_le_maxColorCount_of_no_rainbowSol (strictMono_linearBinFun a b) hχ
          ((show linearBinEq a b = binFunEq (linearBinFun a b) from
            funext fun _ ↦ propext (linearBinEq_iff.trans binFunEq_iff.symm)) ▸ hno)
        rw [maxColorCount_linearBinFun hab] at hle; dsimp only [k] at hle; omega
  have hcnt : alg1ColorCount a b n = k - 1 := by rw [alg1ColorCount_eq hab]; dsimp only [k]; omega
  let χ₀ : IccOne n → Fin (k - 1) := fun x ↦ Fin.cast hcnt (alg1Coloring a b n x)
  exact ⟨hup.1, le_antisymm hup.2 (le_rainbowNumber_of_not_hasRainbowSol (by omega) hup.1 χ₀
    (fun c ↦ let ⟨x, hx⟩ := alg1Coloring_surjective a b n (Fin.cast hcnt.symm c)
      ⟨x, Fin.ext (by simpa [χ₀] using congrArg Fin.val hx)⟩)
    (fun hr ↦ alg1Coloring_no_rainbowSol a b n
      ((hasRainbowSol_comp_injective_iff (Fin.cast_injective hcnt)).mp hr)))⟩

/-- Shift specialization (`main.tex:472`): for `b ≥ 1` and `n ≥ b + 1`,
`rb([n], y = x + b) = b + 1`. -/
theorem rainbowNumber_shiftEq {b n : ℕ} (hb : 1 ≤ b) (hn : b + 1 ≤ n) :
    HasRainbowNumber n (shiftEq b) ∧ rainbowNumber n (shiftEq b) = b + 1 := by
  have hfun : shiftFun b = linearBinFun 1 b := funext fun y ↦ PNat.eq (by simp)
  have heq : shiftEq b = linearBinEq 1 b := funext fun x ↦ propext (by simp [hfun])
  have h := rainbowNumber_linearBinEq (a := 1) (b := b) (n := n)
    (by change 2 ≤ 1 + b; omega) (by change 1 + b ≤ n; omega)
  have hd : (n - b) / ((1 : ℕ+) : ℕ) = n - b := by simp
  rw [heq]; refine ⟨h.1, by rw [h.2, hd]; omega⟩

private lemma not_hasRainbowSol_linearBinEq_one_zero {n k : ℕ} (χ : IccOne n → Fin k) :
    ¬ HasRainbowSol n (linearBinEq 1 0) χ := fun h ↦ by
  obtain ⟨v, hv, hinj⟩ := hasRainbowSol_iff.mp h
  have hv1 : v 1 = v 0 := IccOne.ext (PNat.eq (by
    have h1 := congrArg PNat.val (linearBinEq_iff.mp hv); rw [coe_linearBinFun] at h1
    simpa using h1))
  exact absurd (hinj (congrArg χ hv1.symm)) (by decide)

/-- Disproof for the omitted `(a, b) = (1, 0)` case of `\label{Thm-Rainbow number y=ax+b}`. -/
theorem not_hasRainbowNumber_linearBinEq_one_zero (n : ℕ) :
    ¬ HasRainbowNumber n (linearBinEq 1 0) := fun h ↦ by
  rcases hasRainbowNumber_iff.mp h with ⟨k, hk⟩
  rcases isRainbowThreshold_iff.mp hk with ⟨hk1, hkn, hsol⟩
  obtain ⟨χ, hχ⟩ := exists_exact_coloring_of_le hk1 hkn
  exact not_hasRainbowSol_linearBinEq_one_zero χ (hsol χ hχ)

/-- At `(a, b) = (1, 0)`, `rainbowNumber n (linearBinEq 1 0) = 0`. -/
theorem rainbowNumber_linearBinEq_one_zero (n : ℕ) : rainbowNumber n (linearBinEq 1 0) = 0 := by
  rw [rainbowNumber_def, show {k : ℕ | IsRainbowThreshold n k (linearBinEq 1 0)} = ∅ from
    Set.eq_empty_of_forall_notMem fun k hk ↦
      not_hasRainbowNumber_linearBinEq_one_zero n (hasRainbowNumber_iff.mpr ⟨k, hk⟩),
    Nat.sInf_empty]

/-- Refutation of the literal unguarded statement of `\label{Thm-Rainbow number y=ax+b}`. -/
theorem thm_rainbowNumber_linearBinEq_literal_false :
    ¬ ∀ (a : ℕ+) (b n : ℕ), (a : ℕ) + b ≤ n →
      HasRainbowNumber n (linearBinEq a b) ∧
        rainbowNumber n (linearBinEq a b) = n - (n - b) / (a : ℕ) + 1 :=
  fun h ↦ not_hasRainbowNumber_linearBinEq_one_zero 1 (h 1 0 1 (by simp)).1

/-! ### 2. Monochromatic Parameter, Example, and Observation -/

/-- `μ` is the monochromatic parameter for `y = f(x)`
and `n` if `μ ≥ 1`, an exact `(n - μ)`-coloring of `[n]` avoids rainbow solutions of `y = f(x)`,
and every exact `(n - μ + 1)`-coloring of `[n]` contains one. -/
def IsMonoParam (f : ℕ+ → ℕ+) (n μ : ℕ) : Prop :=
  1 ≤ μ ∧ (∃ χ : IccOne n → Fin (n - μ),
    Function.Surjective χ ∧ ¬ HasRainbowSol n (binFunEq f) χ) ∧
    ∀ χ : IccOne n → Fin (n - μ + 1), Function.Surjective χ → HasRainbowSol n (binFunEq f) χ

/-- Definitional unfolding of `IsMonoParam`. -/
theorem isMonoParam_def (f : ℕ+ → ℕ+) (n μ : ℕ) :
    IsMonoParam f n μ = (1 ≤ μ ∧ (∃ χ : IccOne n → Fin (n - μ),
      Function.Surjective χ ∧ ¬ HasRainbowSol n (binFunEq f) χ) ∧
      ∀ χ : IccOne n → Fin (n - μ + 1), Function.Surjective χ → HasRainbowSol n (binFunEq f) χ) :=
  by rfl

@[simp, grind =] theorem isMonoParam_iff {f : ℕ+ → ℕ+} {n μ : ℕ} :
    IsMonoParam f n μ ↔ 1 ≤ μ ∧ (∃ χ : IccOne n → Fin (n - μ),
      Function.Surjective χ ∧ ¬ HasRainbowSol n (binFunEq f) χ) ∧
      ∀ χ : IccOne n → Fin (n - μ + 1), Function.Surjective χ → HasRainbowSol n (binFunEq f) χ :=
  by rfl

/-- Uniqueness of the monochromatic parameter on `[n]` for `n ≥ 1`. -/
theorem IsMonoParam.unique {f : ℕ+ → ℕ+} {n μ₁ μ₂ : ℕ} (hn : 1 ≤ n)
    (h₁ : IsMonoParam f n μ₁) (h₂ : IsMonoParam f n μ₂) : μ₁ = μ₂ := by
  have hlt {a b : ℕ} (ha : IsMonoParam f n a) (hb : IsMonoParam f n b) (hab : a < b) : False := by
    rcases isMonoParam_iff.mp ha with ⟨_, ⟨χ, hχ, hno⟩, _⟩
    rcases isMonoParam_iff.mp hb with ⟨_, ⟨χb, _, _⟩, hall⟩
    have hnb : 1 ≤ n - b := Fin.pos_iff_nonempty.mpr ⟨χb ⟨1, hn⟩⟩
    obtain ⟨g, hg⟩ := exists_surj_fin_of_le (r := n - b + 1) (k := n - a) (by omega) (by omega)
    obtain ⟨v, hv, hinj⟩ := hasRainbowSol_iff.mp (hall (g ∘ χ) (hg.comp hχ))
    exact hno (hasRainbowSol_iff.mpr ⟨v, hv, fun i j hij ↦ hinj (congrArg g hij)⟩)
  rcases lt_trichotomy μ₁ μ₂ with h | rfl | h
  exacts [(hlt h₁ h₂ h).elim, rfl, (hlt h₂ h₁ h).elim]

/-- Characterization of `IsMonoParam f n μ` in terms of `maxColorCount f n`. -/
theorem isMonoParam_iff_eq_sub_maxColorCount {f : ℕ+ → ℕ+} (hf : StrictMono f) {n μ : ℕ}
    (hn : 1 ≤ n) :
    IsMonoParam f n μ ↔ maxColorCount f n < n ∧ μ = n - maxColorCount f n := by
  rw [isMonoParam_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hμ1, ⟨χ₀, hχ₀, hno₀⟩, hall⟩
    have hpos₀ : 1 ≤ n - μ := Fin.pos_iff_nonempty.mpr ⟨χ₀ ⟨1, hn⟩⟩
    have hle_max := card_le_maxColorCount_of_no_rainbowSol hf hχ₀ hno₀
    have hmax_le : maxColorCount f n ≤ n - μ := by_contra fun hgt ↦ by
      obtain ⟨g, hg⟩ :=
        exists_surj_fin_of_le (r := n - μ + 1) (k := maxColorCount f n) (by omega) (by omega)
      obtain ⟨v, hv, hinj⟩ :=
        hasRainbowSol_iff.mp (hall (g ∘ maxColoring f n) (hg.comp (maxColoring_surjective hf n)))
      exact maxColoring_no_rainbowSol hf n
        (hasRainbowSol_iff.mpr ⟨v, hv, fun i j hij ↦ hinj (congrArg g hij)⟩)
    omega
  · rintro ⟨hmax_lt, rfl⟩
    have heq : n - (n - maxColorCount f n) = maxColorCount f n := by omega
    refine ⟨by omega, ⟨fun x ↦ Fin.cast heq.symm (maxColoring f n x), fun c ↦
      let ⟨x, hx⟩ := maxColoring_surjective hf n (Fin.cast heq c)
      ⟨x, Fin.ext (by simpa using congrArg Fin.val hx)⟩, fun hr ↦ maxColoring_no_rainbowSol hf n
      ((hasRainbowSol_comp_injective_iff (Fin.cast_injective heq.symm)).mp hr)⟩,
      fun χ hχ ↦ by_contra fun hno ↦ by
        have := card_le_maxColorCount_of_no_rainbowSol hf hχ hno; omega⟩

/-- **Repaired Example `\label{Ex-monochromatic parameter}`**: when `2 ≤ a + b` and `a + b ≤ n`,
the monochromatic parameter for `y = ax + b` is `⌊(n - b) / a⌋`. -/
theorem isMonoParam_linearBinFun {a : ℕ+} {b n : ℕ} (hab : 2 ≤ (a : ℕ) + b)
    (hn : (a : ℕ) + b ≤ n) : IsMonoParam (linearBinFun a b) n ((n - b) / (a : ℕ)) := by
  rw [isMonoParam_iff_eq_sub_maxColorCount (strictMono_linearBinFun a b) (by omega),
    maxColorCount_linearBinFun hab]
  have h1 : 1 ≤ (n - b) / (a : ℕ) := (Nat.le_div_iff_mul_le a.pos).mpr (by omega)
  have h2 : (n - b) / (a : ℕ) ≤ n - b := Nat.div_le_self (n - b) (a : ℕ); omega

/-- Disproof of `\label{Ex-monochromatic parameter}` at `(a, b) = (1, 0)`. -/
theorem not_isMonoParam_linearBinFun_one_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMonoParam (linearBinFun 1 0) n ((n - 0) / 1) := fun h ↦ by
  rcases isMonoParam_iff.mp h with ⟨_, ⟨χ, _, _⟩, _⟩
  exact Fin.elim0 (Fin.cast (by omega : n - (n - 0) / 1 = 0) (χ ⟨1, hn⟩))

/-- No `μ` is a monochromatic parameter for `y = x` on `[n]` when `1 ≤ n`. -/
theorem not_exists_isMonoParam_linearBinFun_one_zero {n : ℕ} (hn : 1 ≤ n) (μ : ℕ) :
    ¬ IsMonoParam (linearBinFun 1 0) n μ := fun h ↦ by
  rcases isMonoParam_iff.mp h with ⟨hμ, ⟨χ₀, _, _⟩, hall⟩
  have hpos : 1 ≤ n - μ := Fin.pos_iff_nonempty.mpr ⟨χ₀ ⟨1, hn⟩⟩
  obtain ⟨χ, hχ⟩ := exists_exact_coloring_of_le (n := n) (k := n - μ + 1) (by omega) (by omega)
  exact not_hasRainbowSol_linearBinEq_one_zero χ ((show binFunEq (linearBinFun 1 0) =
    linearBinEq 1 0 from funext fun _ ↦ propext (binFunEq_iff.trans linearBinEq_iff.symm)) ▸
    hall χ hχ)

/-- **Observation (`main.tex:280-285`)**: if `μ` is the monochromatic parameter for `y = f(x)` and
`n ≥ 1`, then `HasRainbowNumber n (binFunEq f)` holds and `rb([n], y = f(x)) = n - μ + 1`. -/
theorem rainbowNumber_eq_of_isMonoParam {f : ℕ+ → ℕ+} {n μ : ℕ} (hn : 1 ≤ n)
    (h : IsMonoParam f n μ) :
    HasRainbowNumber n (binFunEq f) ∧ rainbowNumber n (binFunEq f) = n - μ + 1 := by
  rcases isMonoParam_iff.mp h with ⟨hμ, ⟨χ₀, hχ₀, hno₀⟩, hall⟩
  have hpos₀ : 1 ≤ n - μ := Fin.pos_iff_nonempty.mpr ⟨χ₀ ⟨1, hn⟩⟩
  have hupper := rainbowNumber_le_of_forall_hasRainbowSol (by omega) (by omega) hall
  have hsub : n - μ + 1 - 1 = n - μ := by omega
  let χ₀' : IccOne n → Fin (n - μ + 1 - 1) := fun x ↦ Fin.cast hsub.symm (χ₀ x)
  exact ⟨hupper.1, le_antisymm hupper.2 (le_rainbowNumber_of_not_hasRainbowSol (by omega) hupper.1
    χ₀' (fun c ↦ let ⟨x, hx⟩ := hχ₀ (Fin.cast hsub c)
      ⟨x, Fin.ext (by simpa [χ₀'] using congrArg Fin.val hx)⟩)
    (fun hr ↦ hno₀ ((hasRainbowSol_comp_injective_iff (Fin.cast_injective hsub.symm)).mp hr)))⟩

/-! ### 3. Algorithm 2 and Remark -/

/-- Remark part 1: if `f` is strictly increasing with `f 1 ≥ 2`, `f` has no fixed point. -/
theorem no_fixed_point_of_two_le_f_one {f : ℕ+ → ℕ+} (hf : StrictMono f)
    (hf1 : 2 ≤ (f 1 : ℕ)) : ∀ x : ℕ+, f x ≠ x := fun x hfx ↦ by
  have hlt := add_one_le_of_strictMono_pnat hf hf1 x
  have hval : (f x : ℕ) = (x : ℕ) := congrArg PNat.val hfx; omega

/-- Floor inverse `⌊f⁻¹(n)⌋`: largest `x ∈ [n]` with `f x ≤ n` (or `0` if `n < f 1`). -/
def invFloor (f : ℕ+ → ℕ+) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (IccOne n)).filter (fun x ↦ (f x.val : ℕ) ≤ n)).sup (fun x ↦ (x.val : ℕ))

/-- Definitional unfolding of `invFloor`. -/
theorem invFloor_def (f : ℕ+ → ℕ+) (n : ℕ) :
    invFloor f n = ((Finset.univ : Finset (IccOne n)).filter (fun x ↦ (f x.val : ℕ) ≤ n)).sup
      (fun x ↦ (x.val : ℕ)) := by rfl

/-- `invFloor f n ≤ n` for all `f` and `n`. -/
theorem invFloor_le_n (f : ℕ+ → ℕ+) (n : ℕ) : invFloor f n ≤ n := by
  rw [invFloor_def]; exact Finset.sup_le fun x _ ↦ x.le

/-- For strictly increasing `f : ℕ+ → ℕ+`, `x ≤ invFloor f n` iff `f x ≤ n`. -/
theorem le_invFloor_iff {f : ℕ+ → ℕ+} (hf : StrictMono f) {n : ℕ} {x : ℕ+} :
    (x : ℕ) ≤ invFloor f n ↔ (f x : ℕ) ≤ n := by
  let F := (Finset.univ : Finset (IccOne n)).filter (fun y ↦ (f y.val : ℕ) ≤ n)
  have hF : invFloor f n = F.sup (fun y ↦ (y.val : ℕ)) := invFloor_def f n
  refine ⟨fun hle ↦ ?_, fun hfx ↦ ?_⟩
  · have hne : F.Nonempty := by_contra fun he ↦ by
      have hs : F.sup (fun y ↦ (y.val : ℕ)) = 0 :=
        (Finset.not_nonempty_iff_eq_empty.mp he) ▸ Finset.sup_empty
      have := x.pos; omega
    obtain ⟨y, hyF, hysup⟩ := Finset.exists_mem_eq_sup F hne (fun z ↦ (z.val : ℕ))
    exact le_trans ((PNat.coe_le_coe _ _).mpr (hf.monotone ((PNat.coe_le_coe x y.val).mp
      (by rw [← hysup, ← hF]; exact hle)))) (Finset.mem_filter.mp hyF).2
  · rw [hF]; exact Finset.le_sup (f := fun z : IccOne n ↦ (z.val : ℕ)) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ (⟨x, le_trans ((PNat.coe_le_coe _ _).mpr
        (self_le_of_strictMono_pnat hf x)) hfx⟩ : IccOne n), hfx⟩)

/-- For linear `y = ax + b`, `invFloor (linearBinFun a b) n = (n - b) / a`. -/
theorem invFloor_linearBinFun {a : ℕ+} {b n : ℕ} :
    invFloor (linearBinFun a b) n = (n - b) / (a : ℕ) := by
  have hf := strictMono_linearBinFun a b; apply le_antisymm
  · rcases Nat.eq_zero_or_pos (invFloor (linearBinFun a b) n) with h0 | hpos
    · exact h0 ▸ Nat.zero_le _
    · let t : ℕ+ := ⟨invFloor (linearBinFun a b) n, hpos⟩
      have hfx : (linearBinFun a b t : ℕ) ≤ n := (le_invFloor_iff hf).mp le_rfl
      rw [coe_linearBinFun] at hfx; refine (Nat.le_div_iff_mul_le a.pos).mpr ?_
      change (t : ℕ) * (a : ℕ) ≤ n - b; rw [mul_comm]; omega
  · rcases Nat.eq_zero_or_pos ((n - b) / (a : ℕ)) with h0 | hpos
    · exact h0 ▸ Nat.zero_le _
    · let t : ℕ+ := ⟨(n - b) / (a : ℕ), hpos⟩; change (t : ℕ) ≤ _
      refine (le_invFloor_iff hf).mpr ?_; rw [coe_linearBinFun]
      have := Nat.mul_div_le (n - b) (a : ℕ); have : b ≤ n := by_contra fun hlt ↦ by
        rw [Nat.sub_eq_zero_of_le (le_of_not_ge hlt), Nat.zero_div] at hpos; omega
      change (a : ℕ) * ((n - b) / (a : ℕ)) + b ≤ n; omega

/-- State maintained by Algorithm 2: counter `mu` and visited set `S`. -/
@[ext] structure Alg2State : Type where
  /-- Accumulated monochromatic parameter count. -/
  mu : ℕ
  /-- Set of elements already accounted for. -/
  S : Finset ℕ+

/-- Inner preimage-chain loop of Algorithm 2: while `∃ x ≥ minVal, f x = s`, insert `{s, x}` into
`S`, increment `mu`, and continue at `s := x`; otherwise insert `s` into `S`. -/
noncomputable def alg2Chain (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ))
    (s : ℕ+) (st : Alg2State) : Alg2State := by
  classical exact if h : ∃ x : ℕ+, minVal ≤ x ∧ f x = s then
    alg2Chain f minVal hinc (Classical.choose h) ⟨st.mu + 1, st.S ∪ {s, Classical.choose h}⟩
  else ⟨st.mu, insert s st.S⟩
termination_by (s : ℕ)
decreasing_by
  have hx := Classical.choose_spec h; have hlt := hinc (Classical.choose h) hx.1
  have hfx : (f (Classical.choose h) : ℕ) = (s : ℕ) := congrArg PNat.val hx.2; omega

/-- One outer iteration of Algorithm 2 at `t`. -/
noncomputable def alg2Step (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ))
    (t : ℕ+) (st : Alg2State) : Alg2State := by
  classical exact if t ∈ st.S then st else alg2Chain f minVal hinc t ⟨st.mu + 1, st.S⟩

/-- Outer loop of Algorithm 2 descending from `t` down to `minVal`. -/
noncomputable def alg2LoopWith (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ))
    (t : ℕ) (st : Alg2State) : Alg2State :=
  if ht : (minVal : ℕ) ≤ t then alg2LoopWith f minVal hinc (t - 1)
    (alg2Step f minVal hinc ⟨t, Nat.lt_of_lt_of_le minVal.pos ht⟩ st) else st
termination_by t
decreasing_by have := minVal.pos; omega

/-- Final state returned by Algorithm 2 starting from `invFloor f n` down to `minVal`. -/
noncomputable def alg2FinalWith (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) : Alg2State :=
  alg2LoopWith f minVal hinc (invFloor f n) ⟨0, ∅⟩

/-- Monochromatic parameter computed by the generalized Algorithm 2 with threshold `minVal`. -/
noncomputable def alg2ParamWith (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) : ℕ :=
  (alg2FinalWith f minVal hinc n).mu

/-- Definitional unfolding of `alg2ParamWith`. -/
theorem alg2ParamWith_def (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) :
    alg2ParamWith f minVal hinc n = (alg2FinalWith f minVal hinc n).mu := by rfl

/-- Algorithm 2 for `f : ℕ+ → ℕ+` with `StrictMono f` and `f 1 ≥ 2`. -/
noncomputable def alg2Param (f : ℕ+ → ℕ+) (hf : StrictMono f) (hf1 : 2 ≤ (f 1 : ℕ)) (n : ℕ) :
    ℕ := alg2ParamWith f 1 (fun x _ ↦ add_one_le_of_strictMono_pnat hf hf1 x) n

/-- Definitional unfolding of `alg2Param`. -/
theorem alg2Param_def (f : ℕ+ → ℕ+) (hf : StrictMono f) (hf1 : 2 ≤ (f 1 : ℕ)) (n : ℕ) :
    alg2Param f hf hf1 n =
      alg2ParamWith f 1 (fun x _ ↦ add_one_le_of_strictMono_pnat hf hf1 x) n := by rfl

/-- Modified Algorithm 2 (Remark part 2) starting from `minVal = 2`. -/
noncomputable def alg2ParamFromTwo (f : ℕ+ → ℕ+) (hf : StrictMono f) (hf2 : 3 ≤ (f 2 : ℕ))
    (n : ℕ) : ℕ := alg2ParamWith f 2
  (fun x hx ↦ add_one_le_of_strictMono_pnat_two hf hf2 ((PNat.coe_le_coe 2 x).mpr hx)) n

/-- Definitional unfolding of `alg2ParamFromTwo`. -/
theorem alg2ParamFromTwo_def (f : ℕ+ → ℕ+) (hf : StrictMono f) (hf2 : 3 ≤ (f 2 : ℕ))
    (n : ℕ) : alg2ParamFromTwo f hf hf2 n = alg2ParamWith f 2 (fun x hx ↦
      add_one_le_of_strictMono_pnat_two hf hf2 ((PNat.coe_le_coe 2 x).mpr hx)) n := by rfl

private def Alg2Inv (f : ℕ+ → ℕ+) (minVal : ℕ+) (T t : ℕ) (st : Alg2State) : Prop :=
  st.S.card = st.mu ∧ (∀ u ∈ st.S, minVal ≤ u ∧ (u : ℕ) ≤ T) ∧
    (∀ u : ℕ+, t < (u : ℕ) → (u : ℕ) ≤ T → u ∈ st.S) ∧ (∀ y ∈ st.S, t < (y : ℕ) ∨ f y ∈ st.S)

private def Alg2ChainInv (f : ℕ+ → ℕ+) (minVal : ℕ+) (T t : ℕ) (S₀ : Finset ℕ+)
    (s : ℕ+) (st : Alg2State) : Prop :=
  ((s ∉ st.S ∧ st.S.card + 1 = st.mu) ∨ (s ∈ st.S ∧ st.S.card = st.mu)) ∧
    S₀ ⊆ st.S ∧ s ∉ S₀ ∧ minVal ≤ s ∧ (s : ℕ) ≤ t ∧
    (∀ u ∈ st.S, minVal ≤ u ∧ (u : ℕ) ≤ T) ∧ (∀ z ∈ st.S, z ∈ S₀ ∨ (s : ℕ) ≤ (z : ℕ)) ∧
    (∀ y ∈ st.S, t - 1 < (y : ℕ) ∨ y = s ∨ f y ∈ st.S) ∧
    ((s : ℕ) < t → f s ∈ st.S) ∧ ((∃ z ∈ st.S, (z : ℕ) = t) ∨ (s : ℕ) = t)

private lemma alg2Chain_inv (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ))
    (T t : ℕ) (ht_min : (minVal : ℕ) ≤ t) (htT : t ≤ T) (S₀ : Finset ℕ+)
    (hS₀_cov : ∀ u : ℕ+, t < (u : ℕ) → (u : ℕ) ≤ T → u ∈ S₀)
    (hS₀_fwd : ∀ y ∈ S₀, t < (y : ℕ) ∨ f y ∈ S₀) :
    ∀ (m : ℕ) (s : ℕ+) (st : Alg2State), (s : ℕ) = m → Alg2ChainInv f minVal T t S₀ s st →
      Alg2Inv f minVal T (t - 1) (alg2Chain f minVal hinc s st) := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s st hm hci
    rcases hci with ⟨hcard, hS₀sub, hs_notS₀, hs_min, hs_t, hbounds, hsplit, hfwd, hfs, htp⟩
    have hcard_ins : (insert s st.S).card = st.mu := by
      rcases hcard with ⟨hn, hc⟩ | ⟨hi, hc⟩
      exacts [by rw [Finset.card_insert_of_notMem hn, hc], by rw [Finset.insert_eq_of_mem hi, hc]]
    have hs_next (S' : Finset ℕ+) (hsub : st.S ⊆ S') : t - 1 < (s : ℕ) ∨ f s ∈ S' :=
      (Nat.eq_or_lt_of_le hs_t).elim (fun _ ↦ Or.inl (by have := minVal.pos; omega))
        (fun hslt ↦ Or.inr (hsub (hfs hslt)))
    by_cases h : ∃ x : ℕ+, minVal ≤ x ∧ f x = s <;> rw [alg2Chain] <;> simp only [h, ↓reduceDIte]
    · let x := Classical.choose h; have hx := Classical.choose_spec h
      have hlt_nat : (x : ℕ) + 1 ≤ (s : ℕ) := hx.2 ▸ hinc x hx.1
      have hx_notS₀ : x ∉ S₀ := fun hxS₀ ↦ (hS₀_fwd x hxS₀).elim (fun _ ↦ by omega)
        (fun hfxS₀ ↦ hs_notS₀ (hx.2 ▸ hfxS₀))
      have hx_notS : x ∉ st.S := fun hxS ↦ (hsplit x hxS).elim hx_notS₀ (fun _ ↦ by omega)
      let S₁ : Finset ℕ+ := st.S ∪ {s, x}
      have hS₁_mem : ∀ u, u ∈ S₁ ↔ u ∈ st.S ∨ u = s ∨ u = x := by simp [S₁]; tauto
      have hS₁_card : S₁.card = st.mu + 1 := by
        have hne : x ≠ s := fun e ↦ by have := congrArg PNat.val e; omega
        rw [show S₁ = insert x (insert s st.S) from by ext z; simp [S₁]; tauto,
          Finset.card_insert_of_notMem (by simp [hne, hx_notS]), hcard_ins]
      refine ih (x : ℕ) (by omega) x ⟨st.mu + 1, S₁⟩ rfl
        ⟨Or.inr ⟨(hS₁_mem x).mpr (Or.inr (Or.inr rfl)), hS₁_card⟩,
          fun z hz ↦ (hS₁_mem z).mpr (Or.inl (hS₀sub hz)), hx_notS₀, hx.1, by omega, ?_, ?_, ?_,
          fun _ ↦ by rw [hx.2]; exact (hS₁_mem s).mpr (Or.inr (Or.inl rfl)),
          htp.elim (fun ⟨z, hz, hzt⟩ ↦ Or.inl ⟨z, (hS₁_mem z).mpr (Or.inl hz), hzt⟩)
            (fun hst ↦ Or.inl ⟨s, (hS₁_mem s).mpr (Or.inr (Or.inl rfl)), hst⟩)⟩
      · intro u hu; rcases (hS₁_mem u).mp hu with h | rfl | rfl
        exacts [hbounds u h, ⟨hs_min, le_trans hs_t htT⟩, ⟨hx.1, by omega⟩]
      · intro z hz; rcases (hS₁_mem z).mp hz with h | rfl | rfl
        exacts [(hsplit z h).imp_right fun _ ↦ by omega, Or.inr (by omega), Or.inr le_rfl]
      · intro y hy; rcases (hS₁_mem y).mp hy with hyS | rfl | rfl
        · rcases hfwd y hyS with hgt | rfl | hfy
          exacts [Or.inl hgt, (hs_next S₁ Finset.subset_union_left).imp_right Or.inr,
            Or.inr (Or.inr ((hS₁_mem _).mpr (Or.inl hfy)))]
        · exact (hs_next S₁ Finset.subset_union_left).imp_right Or.inr
        · exact Or.inr (Or.inl rfl)
    · refine ⟨hcard_ins, fun u hu ↦ (Finset.mem_insert.mp hu).elim
          (fun e ↦ e ▸ ⟨hs_min, le_trans hs_t htT⟩) (hbounds u), fun u hu_gt hu_T ↦
          (Nat.lt_or_eq_of_le (show t ≤ (u : ℕ) by omega)).elim
            (fun hgt ↦ Finset.mem_insert_of_mem (hS₀sub (hS₀_cov u hgt hu_T)))
            (fun heq ↦ htp.elim (fun ⟨z, hz, hzt⟩ ↦ Finset.mem_insert_of_mem
                ((PNat.eq (hzt.trans heq) : z = u) ▸ hz))
              (fun hst ↦ (PNat.eq (hst.trans heq) : s = u) ▸ Finset.mem_insert_self s st.S)),
        fun y hy ↦ (Finset.mem_insert.mp hy).elim
          (fun e ↦ e ▸ hs_next (insert s st.S) (Finset.subset_insert s st.S))
          (fun hyS ↦ (hfwd y hyS).elim Or.inl fun h ↦ h.elim
            (fun e ↦ e ▸ hs_next (insert s st.S) (Finset.subset_insert s st.S))
            (fun hfy ↦ Or.inr (Finset.mem_insert_of_mem hfy)))⟩

private lemma alg2LoopWith_inv (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (T t : ℕ) (htT : t ≤ T) :
    ∀ st : Alg2State, ((minVal : ℕ) - 1 ≤ t ∨ t = T ∧ st.S = ∅) → Alg2Inv f minVal T t st →
      Alg2Inv f minVal T ((minVal : ℕ) - 1) (alg2LoopWith f minVal hinc t st) := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro st hmin hinv; by_cases ht : (minVal : ℕ) ≤ t <;> rw [alg2LoopWith] <;>
      simp only [ht, ↓reduceDIte]
    · let tp : ℕ+ := ⟨t, lt_of_lt_of_le minVal.pos ht⟩
      refine ih (t - 1) (by have := minVal.pos; omega) (by omega) _ (Or.inl (by omega)) ?_
      change Alg2Inv f minVal T (t - 1) (alg2Step f minVal hinc tp st)
      rcases hinv with ⟨hcard, hbounds, hcov, hfwd⟩
      by_cases hmem : tp ∈ st.S <;> dsimp only [alg2Step] <;> simp only [hmem, ↓reduceIte]
      · exact ⟨hcard, hbounds, fun u hgt hT ↦ (Nat.lt_or_eq_of_le (show t ≤ (u : ℕ) by
            have := minVal.pos; omega)).elim (fun h ↦ hcov u h hT)
            (fun heq ↦ (PNat.eq heq : tp = u) ▸ hmem),
          fun y hy ↦ (hfwd y hy).imp_left fun _ ↦ by omega⟩
      · exact alg2Chain_inv f minVal hinc T t ht htT st.S hcov hfwd t tp ⟨st.mu + 1, st.S⟩ rfl
          ⟨Or.inl ⟨hmem, by dsimp only; omega⟩, Finset.Subset.rfl, hmem,
            (PNat.coe_le_coe minVal tp).mp ht, le_rfl, hbounds, fun _ ↦ Or.inl,
            fun y hy ↦ (hfwd y hy).imp_left (fun _ ↦ by omega) |>.imp_right Or.inr,
            fun hlt ↦ absurd hlt (lt_irrefl _), Or.inr rfl⟩
    · rcases hmin with hge | ⟨rfl, hS⟩
      · exact (show t = (minVal : ℕ) - 1 by omega) ▸ hinv
      · exact ⟨hinv.1, fun _ h ↦ absurd (hS ▸ h) (Finset.notMem_empty _),
          fun _ _ _ ↦ by omega, fun _ h ↦ absurd (hS ▸ h) (Finset.notMem_empty _)⟩

private lemma alg2Chain_S_subset (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ))
    (m : ℕ) (s : ℕ+) (st : Alg2State) (hm : (s : ℕ) = m) :
    st.S ⊆ (alg2Chain f minVal hinc s st).S := by
  classical
  induction m using Nat.strong_induction_on generalizing s st with
  | ind m ih =>
    by_cases h : ∃ x : ℕ+, minVal ≤ x ∧ f x = s <;> rw [alg2Chain] <;> simp only [h, ↓reduceDIte]
    · let x := Classical.choose h; have hx := Classical.choose_spec h; have := hinc x hx.1
      have hfx : (f x : ℕ) = (s : ℕ) := congrArg PNat.val hx.2
      exact Finset.Subset.trans Finset.subset_union_left
        (ih (x : ℕ) (by omega) x ⟨st.mu + 1, st.S ∪ {s, x}⟩ rfl)
    · exact Finset.subset_insert s st.S

/-- Monotonicity of `S` in `alg2Step`. -/
theorem alg2Step_S_subset (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (t : ℕ+) (st : Alg2State) :
    st.S ⊆ (alg2Step f minVal hinc t st).S := by
  classical
  by_cases hmem : t ∈ st.S <;> dsimp only [alg2Step] <;> simp only [hmem, ↓reduceIte]
  exacts [Finset.Subset.rfl, alg2Chain_S_subset f minVal hinc (t : ℕ) t ⟨st.mu + 1, st.S⟩ rfl]

private lemma alg2FinalWith_inv (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) :
    Alg2Inv f minVal (invFloor f n) ((minVal : ℕ) - 1) (alg2FinalWith f minVal hinc n) :=
  alg2LoopWith_inv f minVal hinc (invFloor f n) (invFloor f n) le_rfl ⟨0, ∅⟩ (Or.inr ⟨rfl, rfl⟩)
    ⟨rfl, by simp, fun _ _ _ ↦ by omega, by simp⟩

/-- Loop invariant of Algorithm 2: at termination, `mu = S.card`. -/
theorem alg2LoopWith_mu_eq_card (f : ℕ+ → ℕ+) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) :
    (alg2FinalWith f minVal hinc n).mu = (alg2FinalWith f minVal hinc n).S.card :=
  (alg2FinalWith_inv f minVal hinc n).1.symm

/-- Exact membership characterization of the final set `S` in Algorithm 2. -/
theorem mem_alg2FinalWith_S_iff {f : ℕ+ → ℕ+} (hf : StrictMono f) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) (u : ℕ+) :
    u ∈ (alg2FinalWith f minVal hinc n).S ↔ minVal ≤ u ∧ (f u : ℕ) ≤ n := by
  have hinv := alg2FinalWith_inv f minVal hinc n; rw [← le_invFloor_iff hf]
  exact ⟨fun hu ↦ hinv.2.1 u hu, fun ⟨hmin, hle⟩ ↦ hinv.2.2.1 u
    (by have := (PNat.coe_le_coe minVal u).mpr hmin; have := minVal.pos; omega) hle⟩

/-- Exact cardinality formula for `alg2ParamWith`. -/
theorem alg2ParamWith_eq {f : ℕ+ → ℕ+} (hf : StrictMono f) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) (n : ℕ) :
    alg2ParamWith f minVal hinc n =
      ((Finset.univ : Finset (IccOne n)).filter
        (fun x ↦ minVal ≤ x.val ∧ (f x.val : ℕ) ≤ n)).card := by
  classical
  rw [alg2ParamWith_def, alg2LoopWith_mu_eq_card]
  have himg : ((Finset.univ : Finset (IccOne n)).filter
      (fun x ↦ minVal ≤ x.val ∧ (f x.val : ℕ) ≤ n)).image IccOne.val =
      (alg2FinalWith f minVal hinc n).S := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_alg2FinalWith_S_iff hf minVal hinc n u]
    exact ⟨fun ⟨x, hx, e⟩ ↦ e ▸ hx, fun ⟨hm, hfx⟩ ↦ ⟨⟨u, le_trans
      ((PNat.coe_le_coe u (f u)).mpr (self_le_of_strictMono_pnat hf u)) hfx⟩, ⟨hm, hfx⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ IccOne.ext h)]

private lemma alg2ParamWith_eq_sub (f : ℕ+ → ℕ+) (hf : StrictMono f) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ))
    (hbelow : ∀ x y : ℕ+, x < y → f x = y → minVal ≤ x) (n : ℕ) :
    alg2ParamWith f minVal hinc n = n - maxColorCount f n := by
  classical
  rw [alg2ParamWith_eq hf minVal hinc n]
  let B := (Finset.univ : Finset (IccOne n)).filter (fun y ↦ y ∉ orbitHeadsFinset f n)
  have hB : B.card = n - maxColorCount f n := by
    rw [maxColorCount_def, show orbitHeadsFinset f n = Finset.univ \ B from by ext y; simp [B],
      Finset.card_sdiff_of_subset (Finset.subset_univ B)]
    have := Finset.card_le_univ B; simp only [Finset.card_univ, card_iccOne] at this ⊢; omega
  rw [← hB]; refine Finset.card_bij (fun x hx ↦ ⟨f x.val, (Finset.mem_filter.mp hx).2.2⟩)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_mem_orbitHeadsFinset_iff).mpr
      ⟨x, (PNat.coe_lt_coe _ _).mp (hinc x.val (Finset.mem_filter.mp hx).2.1), rfl⟩⟩)
    (fun _ _ _ _ h ↦ IccOne.ext (hf.injective (congrArg IccOne.val h))) (fun y hy ↦ by
      rw [Finset.mem_filter, not_mem_orbitHeadsFinset_iff] at hy; obtain ⟨x, hlt, hfx⟩ := hy.2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbelow x.val y.val hlt hfx,
        (congrArg PNat.val hfx) ▸ y.le⟩, IccOne.ext hfx⟩)

private lemma isMonoParam_of_alg2ParamWith (f : ℕ+ → ℕ+) (hf : StrictMono f) (minVal : ℕ+)
    (hinc : ∀ x : ℕ+, minVal ≤ x → (x : ℕ) + 1 ≤ (f x : ℕ)) {n : ℕ} (hn : (f minVal : ℕ) ≤ n)
    (heq : alg2ParamWith f minVal hinc n = n - maxColorCount f n) :
    IsMonoParam f n (alg2ParamWith f minVal hinc n) := by
  have hn1 : 1 ≤ n := le_trans (f minVal).pos hn
  have hpos : 1 ≤ alg2ParamWith f minVal hinc n := by
    rw [alg2ParamWith_eq hf minVal hinc n]
    exact Finset.card_pos.mpr ⟨⟨minVal, le_trans ((PNat.coe_le_coe _ _).mpr
      (self_le_of_strictMono_pnat hf minVal)) hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hn⟩⟩
  rw [heq] at hpos ⊢; exact (isMonoParam_iff_eq_sub_maxColorCount hf hn1).mpr ⟨by omega, rfl⟩

/-- Correctness of Algorithm 2:
`alg2Param f hf hf1 n = n - maxColorCount f n`. -/
theorem alg2Param_eq {f : ℕ+ → ℕ+} (hf : StrictMono f) (hf1 : 2 ≤ (f 1 : ℕ)) (n : ℕ) :
    alg2Param f hf hf1 n = n - maxColorCount f n := by
  rw [alg2Param_def]; exact alg2ParamWith_eq_sub f hf 1
    (fun x _ ↦ add_one_le_of_strictMono_pnat hf hf1 x)
    (fun x _ _ _ ↦ (PNat.coe_le_coe 1 x).mp x.pos) n

/-- Algorithm 2 produces the monochromatic parameter whenever `n ≥ f 1`. -/
theorem alg2Param_isMonoParam {f : ℕ+ → ℕ+} (hf : StrictMono f) (hf1 : 2 ≤ (f 1 : ℕ)) {n : ℕ}
    (hn : (f 1 : ℕ) ≤ n) : IsMonoParam f n (alg2Param f hf hf1 n) := by
  rw [alg2Param_def]; exact isMonoParam_of_alg2ParamWith f hf 1
    (fun x _ ↦ add_one_le_of_strictMono_pnat hf hf1 x) hn (alg2Param_eq hf hf1 n)

/-- Correctness of modified Algorithm 2 (Remark part 2): under `f 1 = 1` and `3 ≤ f 2`,
`alg2ParamFromTwo f hf hf2 n = n - maxColorCount f n`. -/
theorem alg2ParamFromTwo_eq {f : ℕ+ → ℕ+} (hf : StrictMono f) (hf1 : f 1 = 1)
    (hf2 : 3 ≤ (f 2 : ℕ)) (n : ℕ) :
    alg2ParamFromTwo f hf hf2 n = n - maxColorCount f n := by
  rw [alg2ParamFromTwo_def]; refine alg2ParamWith_eq_sub f hf 2
    (fun x hx ↦ add_one_le_of_strictMono_pnat_two hf hf2 ((PNat.coe_le_coe 2 x).mpr hx))
    (fun x y hxy hfx ↦ by_contra fun hlt ↦ ?_) n
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl; rw [← PNat.coe_le_coe] at hlt
  have hx1 : x = 1 := PNat.eq (by have := x.pos; change (x : ℕ) = 1; omega)
  rw [hx1, hf1] at hfx; rw [hx1, ← hfx] at hxy; exact lt_irrefl 1 hxy

/-- Modified Algorithm 2 (Remark part 2) produces the monochromatic parameter whenever `f 1 = 1`,
`f 2 ≥ 3`, and `n ≥ f 2`. -/
theorem alg2ParamFromTwo_isMonoParam {f : ℕ+ → ℕ+} (hf : StrictMono f) (hf1 : f 1 = 1)
    (hf2 : 3 ≤ (f 2 : ℕ)) {n : ℕ} (hn : (f 2 : ℕ) ≤ n) :
    IsMonoParam f n (alg2ParamFromTwo f hf hf2 n) := by
  rw [alg2ParamFromTwo_def]; exact isMonoParam_of_alg2ParamWith f hf 2
    (fun x hx ↦ add_one_le_of_strictMono_pnat_two hf hf2 ((PNat.coe_le_coe 2 x).mpr hx))
    hn (alg2ParamFromTwo_eq hf hf1 hf2 n)

/-- Rainbow number computed via Algorithm 2 when `f` is strictly increasing and `2 ≤ f 1 ≤ n`. -/
theorem rainbowNumber_eq_sub_alg2Param {f : ℕ+ → ℕ+} (hf : StrictMono f) (hf1 : 2 ≤ (f 1 : ℕ))
    {n : ℕ} (hn : (f 1 : ℕ) ≤ n) :
    HasRainbowNumber n (binFunEq f) ∧
      rainbowNumber n (binFunEq f) = n - alg2Param f hf hf1 n + 1 :=
  rainbowNumber_eq_of_isMonoParam (le_trans (by omega) hn) (alg2Param_isMonoParam hf hf1 hn)

/-- Rainbow number computed via modified Algorithm 2 when `f 1 = 1` and `3 ≤ f 2 ≤ n`. -/
theorem rainbowNumber_eq_sub_alg2ParamFromTwo {f : ℕ+ → ℕ+} (hf : StrictMono f) (hf1 : f 1 = 1)
    (hf2 : 3 ≤ (f 2 : ℕ)) {n : ℕ} (hn : (f 2 : ℕ) ≤ n) :
    HasRainbowNumber n (binFunEq f) ∧
      rainbowNumber n (binFunEq f) = n - alg2ParamFromTwo f hf hf2 n + 1 :=
  rainbowNumber_eq_of_isMonoParam (le_trans (by omega) hn)
    (alg2ParamFromTwo_isMonoParam hf hf1 hf2 hn)

end Papers.arxiv_2311_11005
