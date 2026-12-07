module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.ConsequencesKL
import Papers.arxiv_2312_03076.ProtocolMarginal
import Papers.arxiv_2312_03076.SimBoundedRound
import Papers.arxiv_2312_03076.SimBravermanDefs
import Papers.arxiv_2312_03076.SimGeneralDefs
import Papers.arxiv_2312_03076.SimGeneralProb
import Papers.arxiv_2312_03076.SimGeneralProto
import Papers.arxiv_2312_03076.SimGeneralBadEvent
import Papers.arxiv_2312_03076.SimReject
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Compression of Marginal Information (Section 6, `thm:simulation`)

Formalizes Theorem `simulationthoerem` (`main.tex:164-165`, `sim-2.tex:1-245`):
for every $\alpha > 0$, there exists $\Delta > 0$ such that if $p$ is a protocol distribution with
$\mathsf{M}_I(p, f) \le \alpha I$ ($I \ge 1$), $\mu = p(xy)$, and $m_2, \dots, m_C \in \{0, 1\}$,
then $\mathsf{adv}_\mu(\Delta (I + \sqrt{C I} \log_2(C I)), f) \ge 1 / \Delta$.

For `C ≥ 2`, we combine `SimGeneralProto` and `SimGeneralProb` to prove `s2Good_lb` and
`s2Proto_lb`. For `C ≤ 1`, we pad `p` to `2` rounds with a deterministic `Bool` message
(`sim2_pad_to_two`) and invoke `thm_bounded_round_sim`.
-/

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimGeneral

universe u

/-! ### Padding `C ≤ 1` to `r = 2` rounds with `M' 2 = Bool` -/

private theorem sim2_pad_to_two {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : C ≤ 1) {M : Fin (C + 1) → Type}
    [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {f : X → Y → Bool} {I : ℝ} {α : ℝ}
    (hM_inf : marginalInfo I p f ≤ ((α * I : ℝ) : EReal)) :
    ∃ (M' : Fin 3 → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
      (_hM2 : M' ⟨2, by omega⟩ = Bool)
      (p' : PMF (X × Y × Transcript M')),
      IsProtocolDist p' ∧ margXY p' = margXY p ∧
      marginalInfo I p' f ≤ ((α * I : ℝ) : EReal) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  let M' : Fin 3 → Type := fun j =>
    if h : j.val ≤ C then M ⟨j.val, by omega⟩
    else if j.val = 2 then Bool else Unit
  have instFM' : ∀ j, Fintype (M' j) := fun j => by
    dsimp [M']; split_ifs <;> infer_instance
  have instNM' : ∀ j, Nonempty (M' j) := fun j => by
    dsimp [M']; split_ifs <;> infer_instance
  have hM'_le : ∀ (j : Fin 3) (hj : j.val ≤ C), M' j = M ⟨j.val, by omega⟩ :=
    fun j hj => by simp only [M', hj, ↓reduceDIte]
  have hM'_two : ∀ (j : Fin 3), ¬(j.val ≤ C) → j.val = 2 → M' j = Bool := fun j _ h2 => by
    have h2C : ¬(2 ≤ C) := by omega
    simp only [M', h2, h2C, ↓reduceDIte, ↓reduceIte]
  have hM'_unit : ∀ (j : Fin 3), ¬(j.val ≤ C) → j.val ≠ 2 → M' j = Unit :=
    fun j hj h2 => by simp only [M', hj, h2, ↓reduceDIte, ↓reduceIte]
  have hM2 : M' ⟨2, by omega⟩ = Bool := hM'_two ⟨2, by omega⟩ (by dsimp; omega) rfl
  let emb : Transcript M → Transcript M' := fun m j =>
    if h : j.val ≤ C then cast (hM'_le j h).symm (m ⟨j.val, by omega⟩)
    else if h2 : j.val = 2 then cast (hM'_two j h h2).symm false
    else cast (hM'_unit j h h2).symm ()
  let proj : Transcript M' → Transcript M := fun m' j =>
    cast (hM'_le ⟨j.val, by have := j.isLt; omega⟩ (by dsimp; have := j.isLt; omega))
      (m' ⟨j.val, by have := j.isLt; omega⟩)
  have hproj_emb : ∀ m, proj (emb m) = m := fun m => by
    funext j; dsimp only [proj, emb]
    have hj : j.val ≤ C := by have := j.isLt; omega
    simp only [hj, ↓reduceDIte, cast_cast, cast_eq]
  have hemb_inj : Function.Injective emb := Function.LeftInverse.injective hproj_emb
  let p' : PMF (X × Y × Transcript M') := p.map fun t => (t.1, t.2.1, emb t.2.2)
  have hp'_apply : ∀ x y m', (p' (x, y, m')).toReal =
      if m' = emb (proj m') then (p (x, y, proj m')).toReal else 0 := fun x y m' => by
    rw [PMF.map_apply_toReal]
    by_cases hm : m' = emb (proj m')
    · simp only [eq_true hm, ↓reduceIte]
      rw [Finset.sum_eq_single (x, y, proj m')]
      · have hprod : (x, y, m') = (x, y, emb (proj m')) := by rw [← hm]
        dsimp only
        simp only [eq_true hprod, ↓reduceIte]
      · intro t _ ht; split_ifs with h
        · exfalso; apply ht
          have h1 : x = t.1 := congrArg Prod.fst h
          have h2 : y = t.2.1 := congrArg (fun z => z.2.1) h
          have h3 : emb (proj m') = emb t.2.2 := hm.symm.trans (congrArg (fun z => z.2.2) h)
          exact Prod.ext h1.symm (Prod.ext h2.symm (hemb_inj h3).symm)
        · rfl
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [eq_false hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h
      · exfalso; apply hm
        have h3 : m' = emb t.2.2 := congrArg (fun z => z.2.2) h
        rw [h3, hproj_emb]
      · rfl
  have hmargXY : margXY p' = margXY p := by
    ext ⟨x, y⟩; simp [p', margXY_eq_map, PMF.map_comp, Function.comp_def]
  have hM'0 : M' 0 = M 0 := hM'_le 0 (Nat.zero_le C)
  have hemb_zero : ∀ u : Transcript M, cast hM'0 (emb u 0) = u 0 := fun u => by
    apply eq_of_heq
    dsimp only [emb]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    rw [Fin.zero_eta]
  have hmargM0 : ∀ m0, (margM0 p' m0).toReal = (margM0 p (cast hM'0 m0)).toReal := fun m0 => by
    simp only [margM0_eq_map, p', PMF.map_comp, Function.comp_def, PMF.map_apply_toReal]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : m0 = emb t.2.2 0 ↔ cast hM'0 m0 = t.2.2 0 := by
      rw [← hemb_zero t.2.2]
      constructor
      · intro h; rw [h]
      · intro h
        have hc := congrArg (cast hM'0.symm) h
        simpa only [cast_cast, cast_eq] using hc
    by_cases h : m0 = emb t.2.2 0
    · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
    · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]
  have hp'_proto : IsProtocolDist p' := by
    intro x y m'
    rw [hp'_apply]
    have hpre_eq : ∀ (j : Fin 3) (hj : j.val ≤ C) (m : Transcript M),
        (margXPrefixLT p' j (x, prefixLT (emb m) j)).toReal =
          (margXPrefixLT p ⟨j.val, by omega⟩ (x, prefixLT m ⟨j.val, by omega⟩)).toReal ∧
        (margXPrefixLE p' j (x, prefixLE (emb m) j)).toReal =
          (margXPrefixLE p ⟨j.val, by omega⟩ (x, prefixLE m ⟨j.val, by omega⟩)).toReal ∧
        (margYPrefixLT p' j (y, prefixLT (emb m) j)).toReal =
          (margYPrefixLT p ⟨j.val, by omega⟩ (y, prefixLT m ⟨j.val, by omega⟩)).toReal ∧
        (margYPrefixLE p' j (y, prefixLE (emb m) j)).toReal =
          (margYPrefixLE p ⟨j.val, by omega⟩ (y, prefixLE m ⟨j.val, by omega⟩)).toReal := by
      intro j hj m
      have hLT : ∀ t : X × Y × Transcript M,
          prefixLT (emb m) j = prefixLT (emb t.2.2) j ↔
            prefixLT m ⟨j.val, by omega⟩ = prefixLT t.2.2 ⟨j.val, by omega⟩ := fun t => by
        constructor
        · intro h; funext ⟨k, hk⟩
          have hk' := congrFun h ⟨⟨k.val, by omega⟩, by dsimp at hk ⊢; omega⟩
          dsimp only [prefixLT_apply, emb] at hk' ⊢
          have hkc : k.val ≤ C := by omega
          simp only [hkc, ↓reduceDIte] at hk'
          have hab := congrArg (cast (hM'_le ⟨k.val, by omega⟩ hkc)) hk'
          simpa only [cast_cast, cast_eq, Fin.eta] using hab
        · intro h; funext ⟨k, hk⟩
          dsimp only [prefixLT_apply, emb]
          have hkc : k.val ≤ C := by omega
          simp only [hkc, ↓reduceDIte]
          congr 1; exact congrFun h ⟨⟨k.val, by omega⟩, by dsimp at hk ⊢; omega⟩
      have hLE : ∀ t : X × Y × Transcript M,
          prefixLE (emb m) j = prefixLE (emb t.2.2) j ↔
            prefixLE m ⟨j.val, by omega⟩ = prefixLE t.2.2 ⟨j.val, by omega⟩ := fun t => by
        constructor
        · intro h; funext ⟨k, hk⟩
          have hk' := congrFun h ⟨⟨k.val, by omega⟩, by dsimp at hk ⊢; omega⟩
          dsimp only [prefixLE_apply, emb] at hk' ⊢
          have hkc : k.val ≤ C := by omega
          simp only [hkc, ↓reduceDIte] at hk'
          have hab := congrArg (cast (hM'_le ⟨k.val, by omega⟩ hkc)) hk'
          simpa only [cast_cast, cast_eq, Fin.eta] using hab
        · intro h; funext ⟨k, hk⟩
          dsimp only [prefixLE_apply, emb]
          have hkc : k.val ≤ C := by omega
          simp only [hkc, ↓reduceDIte]
          congr 1; exact congrFun h ⟨⟨k.val, by omega⟩, by dsimp at hk ⊢; omega⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [margXPrefixLT_eq_map, margXPrefixLE_eq_map, margYPrefixLT_eq_map,
          margYPrefixLE_eq_map, p',
          PMF.map_comp, Function.comp_def, PMF.map_apply_toReal]
         refine Finset.sum_congr rfl fun t _ => ?_
         simp only [Prod.mk.injEq, hLT, hLE])
    by_cases hm : m' = emb (proj m')
    · simp only [eq_true hm, ↓reduceIte]
      conv_rhs => rw [hm]
      set m := proj m'
      rw [hmargXY, hmargM0, hemb_zero m]
      by_cases hp0 : (p (x, y, m)).toReal = 0
      · rw [hp0]; symm
        have hfac0 := hp x y m; rw [hp0] at hfac0
        rcases mul_eq_zero.mp hfac0.symm with h12 | hprod0
        · rw [h12, zero_mul]
        · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
          have hi_val : i.1.val ≤ C := by have := i.1.isLt; omega
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
            (Finset.mem_univ (⟨⟨i.1.val, by omega⟩, i.2⟩ : {j : Fin 3 // 0 < j.val})) ?_)
          have hpe := hpre_eq ⟨i.1.val, by omega⟩ hi_val m
          dsimp only at hi ⊢
          split_ifs at hi ⊢
          · simp_rw [condMsgGivenX_eq_div]; rw [hpe.1, hpe.2.1]; exact hi
          · simp_rw [condMsgGivenY_eq_div]; rw [hpe.2.2.1, hpe.2.2.2]; exact hi
      · have hpos_m : 0 < (p (x, y, m)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
        have hpos_m' : 0 < (p' (x, y, emb m)).toReal := by
          rw [hp'_apply, hproj_emb]; simpa using hpos_m
        rw [hp x y m]
        have hdummy : ∀ (j : {j : Fin 3 // 0 < j.val}), C < j.1.val →
            (if j.1.val % 2 = 1 then condMsgGivenX p' j.1 x (emb m)
             else condMsgGivenY p' j.1 y (emb m)) = 1 := by
          intro j hj
          have heq_lt_le : ∀ {α_xy : Type u} (f_xy : X × Y × Transcript M' → α_xy),
              ((p'.map fun t => (f_xy t, prefixLE t.2.2 j.1)) (f_xy (x, y, emb m),
                prefixLE (emb m) j.1)).toReal =
              ((p'.map fun t => (f_xy t, prefixLT t.2.2 j.1)) (f_xy (x, y, emb m),
                prefixLT (emb m) j.1)).toReal := fun f_xy => by
            dsimp only [p']
            simp only [PMF.map_comp, Function.comp_def, PMF.map_apply_toReal]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hiff : prefixLE (emb m) j.1 = prefixLE (emb t.2.2) j.1 ↔
                prefixLT (emb m) j.1 = prefixLT (emb t.2.2) j.1 := by
              constructor
              · intro h; funext ⟨k, hk⟩
                exact congrFun h ⟨k, le_of_lt hk⟩
              · intro h; funext ⟨k, hk⟩
                by_cases hlt : k.val < j.1.val
                · exact congrFun h ⟨k, hlt⟩
                · have hkj : k = j.1 := Fin.ext (le_antisymm hk (not_lt.mp hlt))
                  subst hkj; dsimp only [prefixLE_apply, emb]
                  have hnc : ¬(j.1.val ≤ C) := by omega
                  simp only [hnc, ↓reduceDIte]
            by_cases h : f_xy (x, y, emb m) = f_xy (t.1, t.2.1, emb t.2.2) ∧
                prefixLT (emb m) j.1 = prefixLT (emb t.2.2) j.1 <;> simp [h, hiff]
          split_ifs
          · simp_rw [condMsgGivenX_eq_div]
            have h1 : (margXPrefixLE p' j.1 (x, prefixLE (emb m) j.1)).toReal =
                (margXPrefixLT p' j.1 (x, prefixLT (emb m) j.1)).toReal :=
              heq_lt_le Prod.fst
            have hpos_x : 0 < (margXPrefixLT p' j.1 (x, prefixLT (emb m) j.1)).toReal :=
              lt_of_lt_of_le hpos_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                (by rw [margXPrefixLT_eq_map]
                    exact PMF.le_map_apply p' (fun u => (u.1, prefixLT u.2.2 j.1)) (x, y, emb m)))
            rw [h1, div_self hpos_x.ne']
          · simp_rw [condMsgGivenY_eq_div]
            have h1 : (margYPrefixLE p' j.1 (y, prefixLE (emb m) j.1)).toReal =
                (margYPrefixLT p' j.1 (y, prefixLT (emb m) j.1)).toReal :=
              heq_lt_le (fun t => t.2.1)
            have hpos_y : 0 < (margYPrefixLT p' j.1 (y, prefixLT (emb m) j.1)).toReal :=
              lt_of_lt_of_le hpos_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                (by rw [margYPrefixLT_eq_map]
                    exact PMF.le_map_apply p' (fun u => (u.2.1, prefixLT u.2.2 j.1))
                      (x, y, emb m)))
            rw [h1, div_self hpos_y.ne']
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j : {j : Fin 3 // 0 < j.val} => j.1.val ≤ C)]
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : {j : Fin 3 // 0 < j.val} => ¬(j.1.val ≤ C)),
            if j.1.val % 2 = 1 then condMsgGivenX p' j.1 x (emb m)
            else condMsgGivenY p' j.1 y (emb m)) = 1 :=
          Finset.prod_eq_one fun j hj => hdummy j (by have := (Finset.mem_filter.mp hj).2; omega)
        rw [h1, mul_one]
        congr 1
        refine Finset.prod_bij (fun i _ => ⟨⟨i.1.val, by omega⟩, i.2⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.1.isLt; omega⟩)
          (fun a _ b _ h => Subtype.ext (Fin.ext (by
            have hv := congrArg (fun z => z.1.val) h; dsimp at hv; exact hv)))
          (fun j hj => ⟨⟨⟨j.1.val, by have := (Finset.mem_filter.mp hj).2; omega⟩, j.2⟩,
            Finset.mem_univ _, Subtype.ext (Fin.ext rfl)⟩)
          (fun i _ => by
            have hi_val : i.1.val ≤ C := by have := i.1.isLt; omega
            have hpe := hpre_eq ⟨i.1.val, by omega⟩ hi_val m
            dsimp only
            split_ifs
            · simp_rw [condMsgGivenX_eq_div]; rw [hpe.1, hpe.2.1]
            · simp_rw [condMsgGivenY_eq_div]; rw [hpe.2.2.1, hpe.2.2.2])
    · simp only [eq_false hm, ↓reduceIte]
      have hex : ∃ j : Fin 3, C < j.val ∧ m' j ≠ emb (proj m') j := by
        by_contra hall; push Not at hall; apply hm; funext j
        by_cases hj : j.val ≤ C
        · dsimp only [emb, proj]; simp only [hj, ↓reduceDIte, cast_cast, cast_eq]
        · exact hall j (by omega)
      obtain ⟨j0, hj0_gt, hj0_ne⟩ := hex
      have hmarg0 : ∀ v : PMF (X × Y × Transcript M'),
          (∀ t : X × Y × Transcript M, emb t.2.2 j0 ≠ m' j0) →
          (margXPrefixLE p' j0 (x, prefixLE m' j0)).toReal = 0 ∧
          (margYPrefixLE p' j0 (y, prefixLE m' j0)).toReal = 0 := by
        intro _ hno
        constructor <;> (
          simp only [margXPrefixLE_eq_map, margYPrefixLE_eq_map, p', PMF.map_comp,
            Function.comp_def,
            PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exfalso
            have hpre := congrArg Prod.snd h
            have hjeq := congrFun hpre ⟨j0, le_rfl⟩
            exact hno t hjeq.symm
          · rfl)
      have hno : ∀ t : X × Y × Transcript M, emb t.2.2 j0 ≠ m' j0 := by
        intro t heq; apply hj0_ne; rw [← heq]
        dsimp only [emb]; simp only [show ¬(j0.val ≤ C) by omega, ↓reduceDIte]
      have h0s := hmarg0 p' hno
      symm
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_univ (⟨j0, by omega⟩ : {j : Fin 3 // 0 < j.val})) ?_)
      dsimp only; split_ifs
      · simp_rw [condMsgGivenX_eq_div]; rw [h0s.1, zero_div]
      · simp_rw [condMsgGivenY_eq_div]; rw [h0s.2, zero_div]
  have hM' : marginalInfo I p' f ≤ ((α * I : ℝ) : EReal) := by
    refine le_trans ?_ hM_inf
    refine le_sInf fun v hv => ?_
    rcases hv with ⟨q, hq_rect, rfl⟩
    let q' : PMF (X × Y × Transcript M') := q.map fun t => (t.1, t.2.1, emb t.2.2)
    have hq'_apply : ∀ x y m', (q' (x, y, m')).toReal =
        if m' = emb (proj m') then (q (x, y, proj m')).toReal else 0 := fun x y m' => by
      rw [PMF.map_apply_toReal]
      by_cases hm : m' = emb (proj m')
      · simp only [eq_true hm, ↓reduceIte]
        rw [Finset.sum_eq_single (x, y, proj m')]
        · have hprod : (x, y, m') = (x, y, emb (proj m')) := by rw [← hm]
          dsimp only
          simp only [eq_true hprod, ↓reduceIte]
        · intro t _ ht; split_ifs with h
          · exfalso; apply ht
            exact Prod.ext (congrArg Prod.fst h).symm
              (Prod.ext (congrArg (fun z => z.2.1) h).symm
                (hemb_inj (hm.symm.trans (congrArg (fun z => z.2.2) h))).symm)
          · rfl
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [eq_false hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso; apply hm
          have h3 : m' = emb t.2.2 := congrArg (fun z => z.2.2) h
          rw [h3, hproj_emb]
        · rfl
    have hq'_rect : IsRectangularDist (margXY p') q' := by
      rw [hmargXY]
      rcases hq_rect with ⟨A, B, hA, hB, hAB⟩
      refine ⟨fun x m' => if m' = emb (proj m') then A x (proj m') else 0,
        fun y m' => if m' = emb (proj m') then B y (proj m') else 0,
        fun _ m' => by
          dsimp only
          by_cases hm : m' = emb (proj m')
          · simp only [eq_true hm, ↓reduceIte]; exact hA _ _
          · simp only [eq_false hm, ↓reduceIte]; exact le_rfl,
        fun _ m' => by
          dsimp only
          by_cases hm : m' = emb (proj m')
          · simp only [eq_true hm, ↓reduceIte]; exact hB _ _
          · simp only [eq_false hm, ↓reduceIte]; exact le_rfl,
        fun x y m' => ?_⟩
      dsimp only; rw [hq'_apply]
      by_cases hm : m' = emb (proj m')
      · simp only [eq_true hm, ↓reduceIte]; exact hAB x y (proj m')
      · simp only [eq_false hm, ↓reduceIte]; ring
    have hq'_supp : ∀ x y m', (x, y, m') ∈ q'.support ↔
        m' = emb (proj m') ∧ (x, y, proj m') ∈ q.support := fun x y m' => by
      rw [← pmf_toReal_pos_iff, ← pmf_toReal_pos_iff, hq'_apply]
      by_cases hm : m' = emb (proj m')
      · simp [eq_true hm]
      · simp [eq_false hm]
    have hmargYM : ∀ y m, (margYM q' (y, emb m)).toReal = (margYM q (y, m)).toReal :=
      fun y m => by simp only [margYM_apply_toReal, hq'_apply, hproj_emb, ↓reduceIte]
    have hmargXM : ∀ x m, (margXM q' (x, emb m)).toReal = (margXM q (x, m)).toReal :=
      fun x m => by simp only [margXM_apply_toReal, hq'_apply, hproj_emb, ↓reduceIte]
    have hcondAdv : ∀ m, condAdv q' f (emb m) = condAdv q f m := fun m => by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      have hM_eq : (margM q' (emb m)).toReal = (margM q m).toReal := by
        simp only [margM_apply_toReal, hq'_apply, hproj_emb, ↓reduceIte]
      simp only [hq'_apply, hproj_emb, ↓reduceIte, hM_eq]
    have hdist_eq : marginalInfoDist I q' p' f = marginalInfoDist I q p f := by
      simp_rw [marginalInfoDist_eq_iSup]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun ⟨x, y, m'⟩ hm' => ?_
        obtain ⟨hm_eq, hmem⟩ := (hq'_supp x y m').mp hm'
        refine le_iSup₂_of_le (x, y, proj m') hmem ?_
        conv_lhs => rw [hm_eq]
        simp only [marginalInfoTerm_eq_ite, condXGivenYM_eq_div, condYGivenXM_eq_div, hmargXY,
          hp'_apply, hq'_apply,
          hproj_emb, hmargYM, hmargXM, hcondAdv, ↓reduceIte]
        exact le_rfl
      · refine iSup₂_le fun ⟨x, y, m⟩ hm => ?_
        refine le_iSup₂_of_le (x, y, emb m) ((hq'_supp x y (emb m)).mpr
          ⟨by rw [hproj_emb], by rw [hproj_emb]; exact hm⟩) ?_
        simp only [marginalInfoTerm_eq_ite, condXGivenYM_eq_div, condYGivenXM_eq_div, hmargXY,
          hp'_apply, hq'_apply,
          hproj_emb, hmargYM, hmargXM, hcondAdv, ↓reduceIte]
        exact le_rfl
    rw [← hdist_eq]
    exact sInf_le ⟨q', hq'_rect, rfl⟩
  exact ⟨M', instFM', instNM', hM2, p', hp'_proto, hmargXY, hM'⟩

/-! ### Good-event advantage bound and protocol assembly for `C ≥ 2` -/

section WithCtx

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

local instance instFΩρ_gen (c : Sim2Ctx hC hM p f α I) (i : Fin (C - 1)) : Fintype (c.Ω_ρ i) :=
  c.instFΩρ i
local instance instFΩτ_gen (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_τ := c.instFΩτ
local instance instFΩηA_gen (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηA := c.instFΩηA
local instance instFΩηB_gen (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηB := c.instFΩηB
local instance instFR1_gen (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.R := c.pkg1.instFR
local instance instFMsg1_gen (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.Msg := c.pkg1.instFMsg
noncomputable local instance instFS2Rho_gen (c : Sim2Ctx hC hM p f α I) : Fintype (s2Rho c) :=
  Pi.instFintype
noncomputable local instance instFS2Tau_gen (c : Sim2Ctx hC hM p f α I) : Fintype (s2Tau c) :=
  Pi.instFintype
local instance instNeΩηA_gen (c : Sim2Ctx hC hM p f α I) : Nonempty c.Ω_ηA := by
  obtain ⟨a, _⟩ := c.ν_ηA.support_nonempty; exact ⟨a⟩
local instance instNeΩηB_gen (c : Sim2Ctx hC hM p f α I) : Nonempty c.Ω_ηB := by
  obtain ⟨b, _⟩ := c.ν_ηB.support_nonempty; exact ⟨b⟩

/-- Good-event signed-advantage lower bound for `Sim2Ctx`. -/
private theorem s2Good_lb (c : Sim2Ctx hC hM p f α I) :
    (2 : ℝ) ^ (-3 * c.t) *
      ((2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) - 15 * (2 : ℝ) ^ (-c.t) -
        ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) ≤
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : s2Omega c, (s2Nu c ω).toReal *
        (@ite _ (s2Good c xy.1 xy.2 ω) (Classical.propDecidable _)
          (boolSign (xor (decide (condAdv c.q f (s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) < 0))
            (f xy.1 xy.2))) (0)) := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hMe_pos : 0 < c.M_eff := by dsimp [Sim2Ctx.M_eff_eq, Sim2Ctx.Mval_eq]; nlinarith [c.hα, c.hI]
  have ht_pos : 0 < c.t := s2T_pos c
  have hε_pos : 0 < c.ε := s2Eps_pos c
  have ht_ge : 16 ≤ c.t := by
    dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα, c.hI]
  let A_fn : X → Y → Transcript M → ℝ := fun x y m =>
    boolSign (xor (decide (condAdv c.q f m < 0)) (f x y))
  have hA_abs : ∀ x y m, |A_fn x y m| = 1 := fun x y m => by
    dsimp [A_fn, boolSign_eq_ite]; split_ifs <;> norm_num
  let w_fn : X → Y → Transcript M → ℝ := fun x y m =>
    (margXY p (x, y)).toReal *
      ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
        if s2TrueM c x y m0 r1 ρ = m ∧
          s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩)
        then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * ((s2NuRho c ρ).toReal *
          ((s2NuTau c ωτ).toReal *
            (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : s2Hash c,
              (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((s2NuHash c h).toReal *
                (if s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧ s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h)
                 then (1 : ℝ) else 0)))))))
        else 0
  have hgood_rew : (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if s2Good c xy.1 xy.2 ω then A_fn xy.1 xy.2 (s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1)
           else 0)) =
      ∑ u : X × Y × Transcript M,
        if u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
        then w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : s2Omega c => s2TrueM c x y ω.1 ω.2.1 ω.2.2.1)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hSq : (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
    · simp only [hSq, ↓reduceIte]
      dsimp only [w_fn]
      rw [mul_assoc]; congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_filter]
      rw [sum_s2Omega c]
      refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun r1 _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ωτ _ => ?_
      by_cases htm : s2TrueM c x y m0 r1 ρ = m
      · by_cases hE : s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩)
        · simp only [htm, hE, and_self, ↓reduceIte]
          simp only [s2Nu_apply, mul_assoc]
          conv_rhs => simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ηA _ => Finset.sum_congr rfl fun ηB _ =>
            Finset.sum_congr rfl fun h _ => ?_
          have hGd : s2Good c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ↔
              (s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧ s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h)) := by
            constructor
            · exact fun h' => ⟨h'.2.2.1, h'.2.2.2⟩
            · exact fun ⟨hQ, hZ⟩ => ⟨hE, htm ▸ hSq.1, hQ, hZ⟩
          simp only [hGd]; split_ifs <;> ring
        · simp only [htm, hE, and_false, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun ηA _ => Finset.sum_eq_zero fun ηB _ =>
            Finset.sum_eq_zero fun h _ => ?_
          have hng : ¬s2Good c x y (m0, r1, ρ, ωτ, ηA, ηB, h) := fun hg => hE hg.1
          simp [hng]
      · simp only [htm, false_and, ↓reduceIte, zero_mul]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp
    · simp only [hSq, ↓reduceIte]
      by_cases hpm : (x, y, m) ∈ p.support
      · rw [Finset.sum_eq_zero]; · rw [mul_zero]
        intro ω hω
        have htm : s2TrueM c x y ω.1 ω.2.1 ω.2.2.1 = m := (Finset.mem_filter.mp hω).2
        have hng : ¬s2Good c x y ω := fun hg =>
          hSq ⟨htm ▸ hg.2.1, c.hfac_supp x y m hpm (htm ▸ hg.2.2.1.1) (htm ▸ hg.2.2.1.2.1)⟩
        simp [hng]
      · have hp0 : (p (x, y, m)).toReal = 0 := by
          rw [(p.apply_eq_zero_iff _).mpr hpm, ENNReal.toReal_zero]
        have hzero_p : (margXY p (x, y)).toReal *
            ∑ ω ∈ Finset.univ.filter (fun ω : s2Omega c => s2TrueM c x y ω.1 ω.2.1 ω.2.2.1 = m),
              (s2Nu c ω).toReal = 0 := by
          have h1 := s2TrueM_dist c x y m; rw [hp0] at h1; rw [← h1]; congr 1
          rw [Finset.sum_filter]
          rw [sum_s2Omega c]
          refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun r1 _ =>
            Finset.sum_congr rfl fun ρ _ => ?_
          by_cases htm : s2TrueM c x y m0 r1 ρ = m
          · simp only [htm, ↓reduceIte]
            simp only [s2Nu_apply, ← Finset.mul_sum, PMF.sum_toReal, mul_one]
          · simp [htm]
        have hle_pos : (margXY p (x, y)).toReal *
            ∑ ω ∈ Finset.univ.filter (fun ω : s2Omega c => s2TrueM c x y ω.1 ω.2.1 ω.2.2.1 = m),
              (s2Nu c ω).toReal *
                (if s2Good c x y ω then A_fn x y (s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) else 0) ≤ 0 := by
          conv_rhs => rw [← hzero_p]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
          have h1 :
              (if s2Good c x y ω then A_fn x y (s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) else 0) ≤ 1 := by
            split_ifs
            · exact (abs_le.mp (le_of_eq (hA_abs _ _ _))).2
            · norm_num
          simpa using mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        have hge_neg : 0 ≤ (margXY p (x, y)).toReal *
            ∑ ω ∈ Finset.univ.filter (fun ω : s2Omega c => s2TrueM c x y ω.1 ω.2.1 ω.2.2.1 = m),
              (s2Nu c ω).toReal *
                (if s2Good c x y ω then A_fn x y (s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) else 0) := by
          have hneg0 : -((margXY p (x, y)).toReal *
              ∑ ω ∈ Finset.univ.filter (fun ω : s2Omega c => s2TrueM c x y ω.1 ω.2.1 ω.2.2.1 = m),
                (s2Nu c ω).toReal) = 0 := by rw [hzero_p, neg_zero]
          conv_lhs => rw [← hneg0]
          rw [← mul_neg, ← Finset.sum_neg_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
          have h1 :
              -1 ≤ (if s2Good c x y ω then A_fn x y (s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) else 0) := by
            split_ifs
            · exact (abs_le.mp (le_of_eq (hA_abs _ _ _))).1
            · norm_num
          simpa using mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        linarith
  have hw_bounds : ∀ x y m, (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support →
      0 ≤ w_fn x y m ∧ w_fn x y m ≤ (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) := by
    intro x y m hSq
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr (s2Ctx_supp c hSq.2)
    refine ⟨mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))))
        · exact le_rfl), ?_⟩
    calc
      w_fn x y m ≤ (margXY p (x, y)).toReal *
            ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
              if s2TrueM c x y m0 r1 ρ = m then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * ((s2NuRho c ρ).toReal *
                  ((s2NuTau c ωτ).toReal *
                    (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)))))
              else 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m0 _ =>
          Finset.sum_le_sum fun r1 _ => Finset.sum_le_sum fun ρ _ =>
            Finset.sum_le_sum fun ωτ _ => ?_) ENNReal.toReal_nonneg
        split_ifs with h1 h2
        · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
          rw [← h1.1]
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg _ (congrArg _
              (by split_ifs <;> rfl)))).trans_le (s2QZ_bounds c x y m0 r1 ρ ωτ (by rwa [h1.1])).2
        · exact absurd h1.1 h2
        · positivity
        · exact le_rfl
      _ = ((margXY p (x, y)).toReal *
            ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
              if s2TrueM c x y m0 r1 ρ = m then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) *
            (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) := by
        have hsum_τ : ∀ m0 r1 ρ, (∑ ωτ : s2Tau c,
              if s2TrueM c x y m0 r1 ρ = m then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * ((s2NuRho c ρ).toReal *
                  ((s2NuTau c ωτ).toReal *
                    (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)))))
              else 0) =
            (if s2TrueM c x y m0 r1 ρ = m then
              (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) *
              (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) := by
          intro m0 r1 ρ
          by_cases htm : s2TrueM c x y m0 r1 ρ = m
          · simp only [htm, ↓reduceIte]
            have hrew : ∀ ωτ : s2Tau c,
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * ((s2NuRho c ρ).toReal *
                  ((s2NuTau c ωτ).toReal *
                    (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t))))) =
                ((margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
                  (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t))) *
                  (s2NuTau c ωτ).toReal := fun _ => by ring
            simp_rw [hrew, ← Finset.mul_sum, PMF.sum_toReal, mul_one]
          · simp [htm]
        simp_rw [hsum_τ, ← Finset.sum_mul]; ring
      _ = (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) := by
        have hdist : (margXY p (x, y)).toReal *
            (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
              if s2TrueM c x y m0 r1 ρ = m then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
            (p (x, y, m)).toReal :=
          (congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans (s2TrueM_dist c x y m)
        rw [hdist,
          show (p (x, y, m)).toReal * (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) *
            (2 : ℝ) ^ (-3 * c.t)) =
            (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) *
              ((p (x, y, m)).toReal / (p (x, y, m)).toReal) by ring,
          div_self hp_pos.ne', mul_one]
  have hw_lb_R : ∀ x y m,
      (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ setR p (by omega : 0 < C) I c.Mval 16 ∩
        c.q.support →
      (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) * (1 - ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) -
        s2BadMistakes c x y m ≤ w_fn x y m := by
    intro x y m ⟨⟨hS, hR⟩, hqm⟩
    have hpm := s2Ctx_supp c hqm
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hpm
    have hqp_le1 : ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) ≤ 1 := by
      obtain ⟨hg1, hg2, hqp⟩ := c.hfac x y m hqm
      have hS' : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ 3 * c.t := by
        have hKr : 3 * (c.Mval + 16 * I) / I = 3 * c.t := by
          dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; ring
        rw [← hKr]; exact hS
      have hlog : Real.logb 2 (c.g₁ x m * c.g₂ y m) ≤ 3 * c.t := by
        rw [Real.logb_mul hg1.ne' hg2.ne']
        linarith [Int.le_ceil (Real.logb 2 (c.g₁ x m)), (abs_le.mp hS').2]
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      rw [Real.rpow_logb (by norm_num) (by norm_num) (mul_pos hg1 hg2), ← hqp] at hpow
      rw [show (-3 * c.t : ℝ) = -(3 * c.t) by ring, Real.rpow_neg (by norm_num),
        mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith
    have hZ_small : (6 * c.t + 3) * c.ε ≤ 1 := by
      dsimp [Sim2Ctx.ε_eq]
      rw [mul_one_div, div_le_one (by positivity)]
      have h2t : 6 * c.t + 3 ≤ (2 : ℝ) ^ (12 * c.t + 18) := by
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [Real.rpow_def_of_pos (by norm_num)]
        have : (12 * c.t + 18) / 2 ≤ Real.log 2 * (12 * c.t + 18) := by nlinarith
        linarith [Real.add_one_le_exp (Real.log 2 * (12 * c.t + 18))]
      have hsq : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * c.M_eff) := by
        have hC2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
        have hMe : (16 : ℝ) ≤ c.M_eff := by
          dsimp [Sim2Ctx.M_eff_eq, Sim2Ctx.Mval_eq]; nlinarith [c.hα, c.hI]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((C : ℝ) * c.M_eff) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    have hprod_ge : (1 - ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) ≤
        (1 - ((c.T_rep : ℝ) + 2) * c.ε) * (1 - (6 * c.t + 3) * c.ε) := by
      have : 0 ≤ ((c.T_rep : ℝ) + 2) * (6 * c.t + 3) * c.ε ^ 2 := by positivity
      nlinarith
    have hfac_lb : (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) *
          (1 - (6 * c.t + 3) * c.ε) ≤ 1 := by
      have : 0 ≤ 1 - (6 * c.t + 3) * c.ε := by linarith
      nlinarith
    calc
      (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) *
            (1 - ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) - s2BadMistakes c x y m
        ≤ (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) *
            ((1 - ((c.T_rep : ℝ) + 2) * c.ε) * (1 - (6 * c.t + 3) * c.ε)) -
            s2BadMistakes c x y m *
              ((((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) *
                (1 - (6 * c.t + 3) * c.ε)) := by
          have h1 := mul_le_mul_of_nonneg_left hprod_ge
            (show 0 ≤ (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hfac_lb (s2BadMistakes_nonneg c x y m)
          linarith
      _ = ((1 - ((c.T_rep : ℝ) + 2) * c.ε) * (p (x, y, m)).toReal - s2BadMistakes c x y m) *
            ((((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) *
              (1 - (6 * c.t + 3) * c.ε)) := by
          have hcancel : (c.q (x, y, m)).toReal =
              (p (x, y, m)).toReal * ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) :=
            (mul_div_cancel₀ _ hp_pos.ne').symm
          conv_lhs => enter [1, 1, 1]; rw [hcancel]
          ring
      _ ≤ ((margXY p (x, y)).toReal *
            ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
              if s2TrueM c x y m0 r1 ρ = m ∧
                s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
                  fun _ => ⟨0, s2H_pos c⟩)
              then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
                ((s2NuRho c ρ).toReal * (s2NuTau c ωτ).toReal))
              else 0) *
            ((((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) *
              (1 - (6 * c.t + 3) * c.ε)) :=
          mul_le_mul_of_nonneg_right ((s2E_prob_aux c x y m ⟨hR, hpm⟩).trans_eq
            (congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                split_ifs <;> rfl)))
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ w_fn x y m := by
          dsimp only [w_fn]
          rw [mul_assoc, Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m0 _ => ?_) ENNReal.toReal_nonneg
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r1 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ρ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ωτ _ => ?_
          split_ifs with h1
          · rw [mul_assoc, mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
            have hSq' : (x, y, s2TrueM c x y m0 r1 ρ) ∈
                setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support := by
              rw [h1.1]; exact ⟨hS, hqm⟩
            rw [← h1.1]
            exact (s2QZ_bounds c x y m0 r1 ρ ωτ hSq').1.trans_eq
              (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg _ (congrArg _
                  (by split_ifs <;> rfl))))
          · simp
  let stopNone : Set (X × Y × Transcript M) :=
    { u | sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 = none }
  let G_set : Set (X × Y × Transcript M) :=
    setS c.g₁ c.g₂ I c.Mval 16 ∩ setR p (by omega : 0 < C) I c.Mval 16 ∩ stopNone
  have hq_Gc : (c.q.toOuterMeasure G_setᶜ).toReal ≤ 11 * (2 : ℝ) ^ (-c.t) := by
    have hqSR := claim_q_S_lb (by omega : 0 < C) c.hp c.hfac c.hI
      (by norm_num : (3 : ℝ) ≤ 16) c.hq_ub
    have hqSR1 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)ᶜ).toReal ≤
        5 * (2 : ℝ) ^ (-c.t) :=
      hqSR.1.trans_eq (by dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; ring_nf)
    have hqSR2 : (c.q.toOuterMeasure ((setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩
        setS c.g₁ c.g₂ I c.Mval 16)).toReal /
        (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)).toReal ≤
        5 * (2 : ℝ) ^ (-c.t) :=
      hqSR.2.trans_eq (by dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; ring_nf)
    have hqR_num : (c.q.toOuterMeasure ((setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩
        setS c.g₁ c.g₂ I c.Mval 16)).toReal ≤ 5 * (2 : ℝ) ^ (-c.t) := by
      have hqS_le1 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)).toReal ≤ 1 := by
        rw [PMF.toOuterMeasure_apply_toReal, ← PMF.sum_toReal c.q]
        exact Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      by_cases h0 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)).toReal = 0
      · have hcompl : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)).toReal +
            (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)ᶜ).toReal = 1 := by
          simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
          rw [← PMF.sum_toReal c.q]
          exact Finset.sum_congr rfl fun u _ => by
            by_cases h : u ∈ setS c.g₁ c.g₂ I c.Mval 16 <;> simp [h]
        have h2t : (2 : ℝ) ^ (-c.t) ≤ 1 / 65536 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -c.t ≤ -16)).trans
            (le_of_eq (by norm_num))
        linarith [hqSR1]
      · have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-c.t) := by positivity
        have := (div_le_iff₀ hpos).mp hqSR2; nlinarith
    have hstop : (c.q.toOuterMeasure stopNoneᶜ).toReal ≤ (2 : ℝ) ^ (-c.t) := by
      have h1 := sim2_stopT_q_le p c.q (thr := (2 : ℝ) ^ (-3 * c.t)) (by positivity)
      have h2 : (c.q.toOuterMeasure stopNoneᶜ).toReal =
          ∑ u : X × Y × Transcript M,
            if (sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2).isSome
            then (c.q u).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [stopNone]; rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
        cases sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 <;> simp
      rw [h2]
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hsub : G_setᶜ ⊆ (setS c.g₁ c.g₂ I c.Mval 16)ᶜ ∪
        ((setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 16) ∪ stopNoneᶜ := by
      intro u hu
      by_cases hS : u ∈ setS c.g₁ c.g₂ I c.Mval 16
      · by_cases hR : u ∈ setR p (by omega : 0 < C) I c.Mval 16
        · right; intro hn; exact hu ⟨⟨hS, hR⟩, hn⟩
        · left; right; exact ⟨hR, hS⟩
      · left; left; exact hS
    have hmono : (c.q.toOuterMeasure G_setᶜ).toReal ≤
        (c.q.toOuterMeasure ((setS c.g₁ c.g₂ I c.Mval 16)ᶜ ∪
          ((setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 16) ∪
          stopNoneᶜ)).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (c.q.toOuterMeasure.mono hsub)
    have hunion : (c.q.toOuterMeasure ((setS c.g₁ c.g₂ I c.Mval 16)ᶜ ∪
        ((setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 16) ∪
        stopNoneᶜ)).toReal ≤
        (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 16)ᶜ).toReal +
        (c.q.toOuterMeasure ((setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩
          setS c.g₁ c.g₂ I c.Mval 16)).toReal +
        (c.q.toOuterMeasure stopNoneᶜ).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ (setS c.g₁ c.g₂ I c.Mval 16)ᶜ <;>
        by_cases h2 : u ∈ (setR p (by omega : 0 < C) I c.Mval 16)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 16 <;>
        by_cases h3 : u ∈ stopNoneᶜ <;>
        simp only [Set.mem_union, h1, h2, h3, or_self, or_true, true_or, ↓reduceIte] <;>
        linarith [ENNReal.toReal_nonneg (a := c.q u)]
    linarith [hmono, hunion, hqSR1, hqR_num, hstop]
  have hgood_eq : (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (@ite _ (s2Good c xy.1 xy.2 ω) (Classical.propDecidable _)
            (boolSign (xor (decide (condAdv c.q f (s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) < 0))
              (f xy.1 xy.2))) 0)) =
      ∑ u : X × Y × Transcript M,
        if u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
        then w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2 else 0 :=
    (Finset.sum_congr rfl fun _ _ => congrArg _
      (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl))).trans hgood_rew
  rw [hgood_eq]
  have hdiff_le : (2 : ℝ) ^ (-3 * c.t) *
        (∑ u : X × Y × Transcript M, (c.q u).toReal * A_fn u.1 u.2.1 u.2.2) -
      (∑ u : X × Y × Transcript M,
        if u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
        then w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2 else 0) ≤
      (2 : ℝ) ^ (-3 * c.t) *
        (15 * (2 : ℝ) ^ (-c.t) + ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u : X × Y × Transcript M,
            ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t) -
              if u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
              then w_fn u.1 u.2.1 u.2.2 else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hA_le : ∀ d : ℝ, 0 ≤ d → d * A_fn u.1 u.2.1 u.2.2 ≤ d := fun d hd => by
          have := (abs_le.mp (le_of_eq (hA_abs u.1 u.2.1 u.2.2))).2; nlinarith
        by_cases hSq : u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
        · simp only [hSq, ↓reduceIte]
          have hnn : 0 ≤ (c.q u).toReal * (2 : ℝ) ^ (-3 * c.t) - w_fn u.1 u.2.1 u.2.2 := by
            linarith [(hw_bounds u.1 u.2.1 u.2.2 hSq).2]
          have heq : (2 : ℝ) ^ (-3 * c.t) * ((c.q u).toReal * A_fn u.1 u.2.1 u.2.2) -
              w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2 =
              ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t) - w_fn u.1 u.2.1 u.2.2) *
                A_fn u.1 u.2.1 u.2.2 := by ring
          rw [heq]; exact hA_le _ hnn
        · simp only [hSq, ↓reduceIte, sub_zero]
          have heq : (2 : ℝ) ^ (-3 * c.t) * ((c.q u).toReal * A_fn u.1 u.2.1 u.2.2) =
              ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t)) * A_fn u.1 u.2.1 u.2.2 := by ring
          rw [heq]; exact hA_le _ (by positivity)
      _ ≤ ∑ u : X × Y × Transcript M,
            ((2 : ℝ) ^ (-3 * c.t) *
              ((if u ∈ G_setᶜ then (c.q u).toReal else 0) +
               (c.q u).toReal * (((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε)) +
             (if sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 = none
              then s2BadMistakes c u.1 u.2.1 u.2.2 else 0)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hbm_nn := s2BadMistakes_nonneg c u.1 u.2.1 u.2.2
        by_cases hG : u ∈ G_set
        · by_cases hq : u ∈ c.q.support
          · have hSq : u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support := ⟨hG.1.1, hq⟩
            have hst : sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 = none := hG.2
            simp only [hSq, ↓reduceIte, Set.mem_compl_iff, hG, not_true_eq_false, zero_add, hst]
            linarith [hw_lb_R u.1 u.2.1 u.2.2 ⟨hG.1, hq⟩]
          · have hq0 : (c.q u).toReal = 0 := by
              rw [(c.q.apply_eq_zero_iff _).mpr hq, ENNReal.toReal_zero]
            have hSq : u ∉ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support := fun h => hq h.2
            simp only [hSq, ↓reduceIte, hq0, zero_mul, sub_zero, Set.mem_compl_iff, hG,
              not_true_eq_false, add_zero, mul_zero, zero_add]
            split_ifs <;> [exact hbm_nn; exact le_rfl]
        · simp only [Set.mem_compl_iff, hG, not_false_eq_true, ↓reduceIte]
          have hpos_t : 0 ≤ (2 : ℝ) ^ (-3 * c.t) *
              ((c.q u).toReal * (((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε)) := by positivity
          have hbm_ite : 0 ≤ if sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 = none
              then s2BadMistakes c u.1 u.2.1 u.2.2 else 0 := by
            split_ifs <;> [exact hbm_nn; exact le_rfl]
          by_cases hSq : u ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support
          · simp only [hSq, ↓reduceIte]; linarith [(hw_bounds u.1 u.2.1 u.2.2 hSq).1]
          · simp only [hSq, ↓reduceIte, sub_zero]; linarith
      _ = (2 : ℝ) ^ (-3 * c.t) *
            ((c.q.toOuterMeasure G_setᶜ).toReal + ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) +
          (∑ u : X × Y × Transcript M,
            if sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 = none
            then s2BadMistakes c u.1 u.2.1 u.2.2 else 0) := by
        have hG_sum : (∑ u : X × Y × Transcript M, if u ∈ G_setᶜ then (c.q u).toReal else 0) =
            (c.q.toOuterMeasure G_setᶜ).toReal := by
          rw [PMF.toOuterMeasure_apply_toReal]
          exact Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ G_setᶜ <;> simp [h]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hG_sum,
          ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      _ ≤ (2 : ℝ) ^ (-3 * c.t) *
            (11 * (2 : ℝ) ^ (-c.t) + ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) +
          (2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          ((Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans_le
            (s2BadMistakes_sum_le c))
      _ = (2 : ℝ) ^ (-3 * c.t) *
            (15 * (2 : ℝ) ^ (-c.t) + ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) := by ring
  have hsum_qA : (2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) ≤
      ∑ u : X × Y × Transcript M, (c.q u).toReal * A_fn u.1 u.2.1 u.2.2 := by
    dsimp only [A_fn]; rw [expect_signAdv_eq c.q f]
    refine (expect_adv_ge_of_marginalInfoDist hI_pos c.hq_ub).trans (le_of_eq ?_)
    simp_rw [margM_eq_map, PMF.map_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.2.2]
    · simp
    · intro m _ hm; simp [hm]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  nlinarith [mul_le_mul_of_nonneg_left hsum_qA (show 0 ≤ (2 : ℝ) ^ (-3 * c.t) by positivity)]

/-- Public-coin protocol `s2Pi c` for `C ≥ 2`. -/
private noncomputable def s2Pi (c : Sim2Ctx hC hM p f α I) : PublicCoin X Y Bool :=
  (pmfProd (s2Nu c) (PMF.uniformOfFintype Bool)).map fun r => s2DetProto c r.1 r.2

private theorem s2Proto_lb (c : Sim2Ctx hC hM p f α I) {Δ : ℝ}
    (hΔ : (2 : ℝ) ^ (4 * α + 72) ≤ Δ) :
    1 / Δ ≤ protoAdvDist (s2Pi c) (margXY p) f := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hMe_pos : 0 < c.M_eff := by dsimp [Sim2Ctx.M_eff_eq, Sim2Ctx.Mval_eq]; nlinarith [c.hα, c.hI]
  have ht_pos : 0 < c.t := s2T_pos c
  have hε_pos : 0 < c.ε := s2Eps_pos c
  have ht_ge : 16 ≤ c.t := by
    dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα, c.hI]
  have ht_le : c.t ≤ α + 17 := by
    dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; rw [div_le_iff₀ hI_pos]; nlinarith [c.hα, c.hI]
  have hadv_eq : protoAdvDist (s2Pi c) (margXY p) f =
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if (s2OutOpt c xy.1 xy.2 ω).isSome then
            boolSign (xor ((s2OutOpt c xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) :=
    protoAdvDist_of_abort_protocol (margXY p) (s2Nu c) f
      (fun x y ω => (s2OutOpt c x y ω).isSome)
      (fun x y ω => (s2OutOpt c x y ω).getD false)
      (s2DetProto c)
      (fun x y ω b => by rw [s2DetProto_run]; cases s2OutOpt c x y ω <;> simp)
  rw [hadv_eq]
  have hsplit_adv : (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if s2Good c xy.1 xy.2 ω then
            boolSign (xor (decide (condAdv c.q f (s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) < 0))
              (f xy.1 xy.2))
           else 0)) -
      (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if s2G c xy.1 xy.2 ω ∧ ¬s2Good c xy.1 xy.2 ω then (1 : ℝ) else 0)) ≤
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if (s2OutOpt c xy.1 xy.2 ω).isSome then
            boolSign (xor ((s2OutOpt c xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun xy _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
    rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hGd : s2Good c xy.1 xy.2 ω
    · have hout := s2Good_ok c xy.1 xy.2 ω hGd
      rw [hout]; simp [eq_true hGd]
    · by_cases hG : s2G c xy.1 xy.2 ω
      · have his : (s2OutOpt c xy.1 xy.2 ω).isSome = true := hG
        simp only [eq_false hGd, eq_true hG, eq_true his, not_false_eq_true, and_self,
          ↓reduceIte, zero_sub]
        cases (s2OutOpt c xy.1 xy.2 ω).getD false <;> cases f xy.1 xy.2 <;>
          norm_num [boolSign_eq_ite]
      · have his : ¬((s2OutOpt c xy.1 xy.2 ω).isSome = true) := hG
        simp only [eq_false hGd, eq_false hG, eq_false his, false_and, ↓reduceIte, sub_zero,
          le_rfl]
  have hnum_eps : ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε ≤ (2 : ℝ) ^ (-4 * c.t - 10) := by
    have hT_le : (c.T_rep : ℝ) ≤ (2 : ℝ) ^ (7 * c.t) * Real.sqrt ((C : ℝ) * c.M_eff) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * c.M_eff) := by
      have hC2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      have hMe : (16 : ℝ) ≤ c.M_eff := by
        dsimp [Sim2Ctx.M_eff_eq, Sim2Ctx.Mval_eq]; nlinarith [c.hα, c.hI]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((C : ℝ) * c.M_eff) := Real.sqrt_le_sqrt (by nlinarith)
    have h6t : 6 * c.t + 6 ≤ (2 : ℝ) ^ (c.t + 8) := by
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : (2 : ℝ) ^ (c.t + 8) = 256 * (2 : ℝ) ^ c.t := by
        rw [Real.rpow_add (by norm_num)]; norm_num; ring
      have h2 : 1 + c.t / 2 ≤ (2 : ℝ) ^ c.t := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have : c.t / 2 ≤ Real.log 2 * c.t := by nlinarith
        linarith [Real.add_one_le_exp (Real.log 2 * c.t)]
      rw [h1]; linarith
    have hnum : (c.T_rep : ℝ) + 6 * c.t + 5 ≤
        (2 : ℝ) ^ (8 * c.t + 8) * Real.sqrt ((C : ℝ) * c.M_eff) := by
      have hpow : (2 : ℝ) ^ (7 * c.t) + (2 : ℝ) ^ (c.t + 8) ≤ (2 : ℝ) ^ (8 * c.t + 8) := by
        have h1 : (2 : ℝ) ^ (7 * c.t) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (8 * c.t + 8) := by
          have : (2 : ℝ) ^ (8 * c.t + 8) = 2 * (2 : ℝ) ^ (8 * c.t + 7) := by
            rw [show (8 * c.t + 8 : ℝ) = (8 * c.t + 7) + 1 by ring,
              Real.rpow_add (by norm_num), Real.rpow_one]; ring
          rw [this]; linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show 7 * c.t ≤ 8 * c.t + 7 by linarith)]
        have h2 : (2 : ℝ) ^ (c.t + 8) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (8 * c.t + 8) := by
          have : (2 : ℝ) ^ (8 * c.t + 8) = 2 * (2 : ℝ) ^ (8 * c.t + 7) := by
            rw [show (8 * c.t + 8 : ℝ) = (8 * c.t + 7) + 1 by ring,
              Real.rpow_add (by norm_num), Real.rpow_one]; ring
          rw [this]; linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show c.t + 8 ≤ 8 * c.t + 7 by linarith)]
        linarith
      nlinarith
    dsimp [Sim2Ctx.ε_eq]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hmul : (2 : ℝ) ^ (-4 * c.t - 10) *
        ((2 : ℝ) ^ (12 * c.t + 18) * Real.sqrt ((C : ℝ) * c.M_eff)) =
        (2 : ℝ) ^ (8 * c.t + 8) * Real.sqrt ((C : ℝ) * c.M_eff) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf
    rw [hmul]; exact hnum
  have hdelta_le : deltaConst * c.Mval / (12 * I) ≤ c.t / 180 := by
    have hM_le : c.Mval ≤ c.t * I := by
      dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq,
        Sim2Ctx.M_eff_eq]; rw [div_mul_cancel₀ _ hI_pos.ne']; linarith
    rw [div_le_iff₀ (by positivity)]; dsimp [deltaConst_eq_val]; nlinarith
  have hpow_adv : (2 : ℝ) ^ (-c.t / 180) ≤ (2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_mul, neg_div, neg_div]; linarith)
  have h15_le : 15 * (2 : ℝ) ^ (-c.t) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-c.t / 180) := by
    have h1 : (2 : ℝ) ^ (-c.t) = (2 : ℝ) ^ (-c.t / 180) * (2 : ℝ) ^ (-179 * c.t / 180) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h2 : (2 : ℝ) ^ (-179 * c.t / 180) ≤ (2 : ℝ) ^ (-15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-15 : ℝ) = 1 / 32768 := by norm_num
    rw [h1]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-c.t / 180)]
  have heps_in : ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-c.t / 180) := by
    have h1 : (2 : ℝ) ^ (-4 * c.t - 10) ≤ (2 : ℝ) ^ (-c.t / 180 - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-c.t / 180 - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-c.t / 180) := by
      rw [show -c.t / 180 - 2 = -c.t / 180 + (-2 : ℝ) by ring, Real.rpow_add (by norm_num)]
      norm_num; ring
    linarith
  have heps_out : ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
    have h1 : (2 : ℝ) ^ (-4 * c.t - 10) ≤ (2 : ℝ) ^ (-3 * c.t - c.t / 180 - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-3 * c.t - c.t / 180 - 2) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
      rw [show -3 * c.t - c.t / 180 - 2 = (-3 * c.t - c.t / 180) + (-2 : ℝ) by ring,
        Real.rpow_add (by norm_num)]; norm_num; ring
    linarith
  have hmain : (1 / 2 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) ≤
      (2 : ℝ) ^ (-3 * c.t) *
        ((2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) - 15 * (2 : ℝ) ^ (-c.t) -
          ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) := by
    have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t / 180) ≤
        (2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) - 15 * (2 : ℝ) ^ (-c.t) -
          ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ (-3 * c.t) by positivity)
    rw [show (2 : ℝ) ^ (-3 * c.t) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t / 180)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-3 * c.t) * (2 : ℝ) ^ (-c.t / 180)) by ring,
      ← Real.rpow_add (by norm_num),
      show -3 * c.t + -c.t / 180 = -3 * c.t - c.t / 180 by ring] at this
    exact this
  have hfinal_pow : 1 / Δ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
    have h1 : 1 / Δ ≤ (2 : ℝ) ^ (-(4 * α + 72)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (by positivity) hΔ
    have h2 : (2 : ℝ) ^ (-(4 * α + 72)) ≤ (2 : ℝ) ^ (-3 * c.t - c.t / 180 - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-3 * c.t - c.t / 180 - 2) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
      rw [show -3 * c.t - c.t / 180 - 2 = (-3 * c.t - c.t / 180) + (-2 : ℝ) by ring,
        Real.rpow_add (by norm_num)]; norm_num; ring
    linarith
  have hgood_lb' : (2 : ℝ) ^ (-3 * c.t) *
      ((2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) - 15 * (2 : ℝ) ^ (-c.t) -
        ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε) ≤
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          if s2Good c xy.1 xy.2 ω then
            boolSign (xor (decide (condAdv c.q f (s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) < 0))
              (f xy.1 xy.2))
          else 0 :=
    (s2Good_lb c).trans_eq (Finset.sum_congr rfl fun _ _ => congrArg _
      (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl)))
  have hbad_le' : (∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : s2Omega c, (s2Nu c ω).toReal *
        if s2G c xy.1 xy.2 ω ∧ ¬s2Good c xy.1 xy.2 ω then (1 : ℝ) else 0) ≤
      ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε :=
    (Finset.sum_congr rfl fun _ _ => congrArg _
      (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl))).trans_le (s2Bad_le c)
  linarith [hsplit_adv, hgood_lb', hbad_le']

end WithCtx
end SimGeneral
end Papers.arxiv_2312_03076

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimGeneralPublic

universe u

/-- **Theorem (`simulationthoerem`, `main.tex:164-165`, `sim-2.tex:1-245`)**:
For every `α > 0`, there exists `Δ > 0` such that if `p` is a protocol distribution with
`m_2, ..., m_C ∈ Bool`, `I ≥ 1`, and `marginalInfo I p f ≤ α * I`, then
`advDist (margXY p) (Δ * (I + √(C * I) * log₂(C * I))) f ≥ 1 / Δ`. -/
theorem thm_simulation {α : ℝ} (hα : 0 < α) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ {X Y : Type u} [Fintype X] [Fintype Y] {C : ℕ}
        {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        (_hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
        {p : PMF (X × Y × Transcript M)} (_hp : IsProtocolDist p)
        {f : X → Y → Bool} {I : ℝ} (_hI : 1 ≤ I),
        marginalInfo I p f ≤ ((α * I : ℝ) : EReal) →
        1 / Δ ≤ advDist (margXY p)
          (Δ * (I + Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I))) f := by
  obtain ⟨Δb, hΔb_pos, hbr⟩ := thm_bounded_round_sim.{u} hα
  let Δ : ℝ := max ((2 : ℝ) ^ (9 * α + 175)) (max (4 * Δb) ((2 : ℝ) ^ (4 * α + 72)))
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Δ, hΔ_pos, ?_⟩
  intro X Y _ _ C M _ _ hM p hp f I hI hM_inf
  have hSL_nn : 0 ≤ Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I) := by
    by_cases hC0 : C = 0
    · simp [hC0]
    · have hCI : (1 : ℝ) ≤ (C : ℝ) * I := by
        have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
        nlinarith
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.logb_nonneg (by norm_num) hCI)
  by_cases hC2 : 2 ≤ C
  · obtain ⟨c⟩ := exists_sim2Ctx hC2 hM hp hα hI hM_inf
    simp_rw [advDist_eq_sSup]
    refine le_trans (s2Proto_lb c ((le_max_right _ _).trans (le_max_right _ _)))
      (le_csSup ?_ ⟨s2Pi c, ?_, rfl⟩)
    · refine ⟨1, ?_⟩; rintro _ ⟨π', _, rfl⟩; exact protoAdvDist_le_one π' (margXY p) f
    · intro proto hmem
      rw [s2Pi, PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨ω, b⟩, _, rfl⟩ := hmem
      exact (s2DetProto_depth c ω b).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hC1 : C ≤ 1 := by omega
    obtain ⟨M', _, _, hM2, p', hp', hmarg', hM'⟩ := sim2_pad_to_two hC1 hp hM_inf
    have hadv_r := hbr (by omega : 2 ≤ 2) hM2 hp' hI hM'
    rw [hmarg'] at hadv_r
    have h4Δb : 4 * Δb ≤ Δ := (le_max_left _ _).trans (le_max_right _ _)
    have hcost_le : Δb * ((2 : ℕ) : ℝ) * (I + Real.logb 2 ((2 : ℕ) : ℝ)) ≤
        Δ * (I + Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) := by
      push_cast
      rw [Real.logb_self_eq_one (by norm_num)]
      nlinarith
    have hmono : advDistRounds 2 (margXY p)
          (Δb * ((2 : ℕ) : ℝ) * (I + Real.logb 2 ((2 : ℕ) : ℝ))) f ≤
        advDist (margXY p) (Δ * (I + Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I))) f := by
      simp_rw [advDistRounds_eq_sSup, advDist_eq_sSup]
      have hc0_nn : 0 ≤ Δb * ((2 : ℕ) : ℝ) * (I + Real.logb 2 ((2 : ℕ) : ℝ)) := by
        push_cast; rw [Real.logb_self_eq_one (by norm_num)]; nlinarith
      refine csSup_le ⟨protoAdvDist (PMF.pure (Protocol.output false)) (margXY p) f,
        ⟨PMF.pure (Protocol.output false),
          ⟨fun proto hp => by
            rw [PMF.mem_support_pure_iff] at hp; subst hp
            simpa [Protocol.depth_output] using hc0_nn,
           fun proto hp => by
            rw [PMF.mem_support_pure_iff] at hp; subst hp; simp⟩, rfl⟩⟩ ?_
      rintro _ ⟨π', ⟨hc', _⟩, rfl⟩
      refine le_csSup ?_ ⟨π', fun proto hp => (hc' proto hp).trans hcost_le, rfl⟩
      refine ⟨1, ?_⟩; rintro _ ⟨π'', _, rfl⟩; exact protoAdvDist_le_one π'' (margXY p) f
    have hinv : 1 / Δ ≤ 1 / Δb := one_div_le_one_div_of_le hΔb_pos (by linarith)
    exact hinv.trans (hadv_r.trans hmono)

end SimGeneralPublic

end Papers.arxiv_2312_03076
