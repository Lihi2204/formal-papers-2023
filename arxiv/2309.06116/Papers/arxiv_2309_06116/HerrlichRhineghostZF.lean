module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Zalán Molnár, Alexa
   Gopaulsingh, "Distinguishing colorings, proper colorings, and covering properties without the
   Axiom of Choice", arXiv:2309.06116, https://arxiv.org/abs/2309.06116, DOI:
   https://doi.org/10.26493/1855-3974.3233.185. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2309_06116.LebesgueZF
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Internal Heine–Borel, Herrlich–Rhineghost Theorem, and Agreement on `Set.univ`

Formalizes inside an arbitrary transitive $\mathsf{ZF}$ model `M : ZFClass.{u}` (`M.IsZFModel`):
1. Internal Heine–Borel lower bound for closed intervals
   (`le_zfIntervalSeqLength_of_cover_closedInterval`) and exact `zfLebesgueOuterMeasure` /
   `zfLebesgueMeasure` of open intervals.
2. Choice-free finite-union Steinhaus argument and the internal Herrlich–Rhineghost positive-measure
   difference property (`exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueMeasure_pos` and
   `exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueOuterMeasure_pos_of_lt_top`).
3. Exact coincidence with ambient `MeasureTheory.volume` and `MeasureTheory.NullMeasurableSet` when
   `M = Set.univ`.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

open scoped ENNReal

/-! ### 0. Private Definability and Tail-Sequence Helpers -/

private lemma hrVecCons_succ {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs := funext fun i ↦ Matrix.cons_val_succ a xs i

private def IsHRDT (M : ZFClass.{u}) (k : ℕ) (t : (Fin k → M) → ZFSet.{u}) : Prop :=
  (∀ xs, t xs ∈ M) ∧ ZFClass.IsDef M (k + 1) (fun xs ↦ (xs 0).1 = t (xs ∘ Fin.succ))

private lemma hrVar {M : ZFClass.{u}} {k : ℕ} (i : Fin k) :
    IsHRDT M k (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, ZFClass.IsDef.of_eq 0 i.succ⟩

private lemma hrConst {M : ZFClass.{u}} {k : ℕ} {c : ZFSet.{u}} (hc : c ∈ M) :
    IsHRDT M k (fun _ ↦ c) := ⟨fun _ ↦ hc, ZFClass.IsDef.of_const_eq 0 ⟨c, hc⟩⟩

private lemma IsHRDT.lift {M : ZFClass.{u}} {k : ℕ} {t : (Fin k → M) → ZFSet.{u}}
    (ht : IsHRDT M k t) : IsHRDT M (k + 1) (fun xs ↦ t (xs ∘ Fin.succ)) :=
  ⟨fun xs ↦ ht.1 (xs ∘ Fin.succ),
    (ht.2.relabel (Fin.cases 0 (fun j ↦ j.succ.succ))).congr fun xs ↦ by
      rw [show (xs ∘ Fin.cases 0 (fun j : Fin k ↦ j.succ.succ)) ∘ Fin.succ =
        (xs ∘ Fin.succ) ∘ Fin.succ from funext fun _ ↦ rfl]; rfl⟩

private lemma IsHRDT.eq {M : ZFClass.{u}} {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsHRDT M k t₁) (ht₂ : IsHRDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs = t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and ht₂.2)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, hrVecCons_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsHRDT.mem {M : ZFClass.{u}} {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsHRDT M k t₁) (ht₂ : IsHRDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hrVecCons_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsHRDT.sub {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsHRDT M k t₁) (ht₂ : IsHRDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs ⊆ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex (ht₂.lift.2.and
    ((ZFClass.zfDef_sub.toIsDef hM).relabel ![1, 0]))))).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hrVecCons_succ]
    exact ⟨fun h ↦ ⟨⟨_, ht₁.1 xs⟩, rfl, ⟨_, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hs⟩ ↦ h1 ▸ h2 ▸ hs⟩

private lemma IsHRDT.pair {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsHRDT M k t₁) (ht₂ : IsHRDT M k t₂) :
    IsHRDT M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hrVecCons_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsHRDT.bex {M : ZFClass.{u}} (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsHRDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((hrVar 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, hrVecCons_succ]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma IsHRDT.ball {M : ZFClass.{u}} (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsHRDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((hrVar 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, hrVecCons_succ]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma hrSep_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private lemma mem_natZF_exists :
    ∀ {N : ℕ} {x : ZFSet.{u}}, x ∈ natZF N → ∃ n < N, x = natZF n
  | 0, x, hx => by rw [natZF_zero] at hx; exact absurd hx (ZFSet.notMem_empty _)
  | N + 1, x, hx => by
    rw [natZF_succ, ZFSet.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact ⟨N, Nat.lt_succ_self N, rfl⟩
    · obtain ⟨n, hn, rfl⟩ := mem_natZF_exists hx
      exact ⟨n, Nat.lt_succ_of_lt hn, rfl⟩

private lemma zfTailSeq_exists {M : ZFClass.{u}} (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) (K : ℕ) :
    ∃ g, IsZFIntervalSeq M g ∧
      (∀ n : ℕ, zfIntervalEndpoints M g n = zfIntervalEndpoints M f (n + K)) ∧
      zfIntervalSeqLength M g = ∑' n : ℕ, zfIntervalTermLen M f (n + K) := by
  have hf' := isZFIntervalSeq_iff.mp hf
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have haddM := natAddSet_mem hM
  have hKM : natZF.{u} K ∈ M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨K, rfl⟩)
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  let g : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ n ∈ ZFSet.omega, ∃ n' ∈ ZFSet.omega, ∃ p ∈ (realsZF M).prod (realsZF M),
      np = ZFSet.pair n p ∧ ZFSet.pair (ZFSet.pair n (natZF K)) n' ∈ natAddSet ∧
      ZFSet.pair n' p ∈ f
  have hgM : g ∈ M := hrSep_mem hM hdomM <|
    (hrConst hωM).bex htr <| (hrConst hωM).bex htr <|
      (hrConst (hrud.prod_mem hrM hrM)).bex htr <|
        ((hrVar 3).eq ((hrVar 2).pair hM (hrVar 0))).and <|
        ((((hrVar 2).pair hM (hrConst hKM)).pair hM (hrVar 1)).mem (hrConst haddM)).and
          (((hrVar 1).pair hM (hrVar 0)).mem (hrConst hf'.1))
  have hfunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) g := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    obtain ⟨p, hpf, _⟩ := hf'.2.2 (natZF (n + K)) (mem_omega_iff_exists_natZF.mpr ⟨n + K, rfl⟩)
    have hpR := (ZFSet.pair_mem_prod.mp (hf'.2.1 hpf)).2
    refine ⟨p, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hpR⟩,
      natZF n, hx, natZF (n + K), mem_omega_iff_exists_natZF.mpr ⟨n + K, rfl⟩,
      p, hpR, rfl, pair_mem_natAddSet_iff.mpr rfl, hpf⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, xn, hxn, xn', hxn', p', _, hEq, hadd, hpf'⟩ := ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨n₀, rfl⟩ := mem_omega_iff_exists_natZF.mp hxn
    obtain rfl := natZF_injective hnEq
    obtain ⟨n', rfl⟩ := mem_omega_iff_exists_natZF.mp hxn'
    have hnk : n + K = n' := pair_mem_natAddSet_iff.mp hadd
    subst hnk
    exact (hf'.2.2 (natZF (n + K)) (mem_omega_iff_exists_natZF.mpr ⟨n + K, rfl⟩)).unique hpf' hpf
  have hg : IsZFIntervalSeq M g := isZFIntervalSeq_iff.mpr ⟨hgM, hfunc⟩
  have hend : ∀ n : ℕ, zfIntervalEndpoints M g n = zfIntervalEndpoints M f (n + K) := fun n ↦ by
    obtain ⟨a, haR, b, hbR, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf (n + K)
    have hmem' : ZFSet.pair (natZF n) (ZFSet.pair a b) ∈ g := ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        ZFSet.pair_mem_prod.mpr ⟨haR, hbR⟩⟩,
        natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        natZF (n + K), mem_omega_iff_exists_natZF.mpr ⟨n + K, rfl⟩,
        ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨haR, hbR⟩, rfl,
        pair_mem_natAddSet_iff.mpr rfl, hmem⟩
    rw [zfIntervalEndpoints_eq hg haR hbR hmem', hEq]
  have hlen : zfIntervalSeqLength M g = ∑' n : ℕ, zfIntervalTermLen M f (n + K) := by
    simp_rw [zfIntervalSeqLength_def, zfIntervalTermLen_def, hend]
  exact ⟨g, hg, hend, hlen⟩

/-! ### 1. Internal Heine–Borel and Exact Measure of Open Intervals -/

private lemma icc_subset_iUnion_lt_iff {p r : ℝ} (hpr : p ≤ r) (N : ℕ) (a b : ℕ → ℝ) :
    (Set.Icc p r ⊆ ⋃ n < N, Set.Ioo (a n) (b n)) ↔
      (∃ n < N, a n < p ∧ p < b n) ∧
        (∀ n < N, p ≤ b n → b n ≤ r → ∃ m < N, a m < b n ∧ b n < b m) := by
  constructor
  · intro hsub
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn, h1, h2⟩ := Set.mem_iUnion₂.mp (hsub ⟨le_rfl, hpr⟩)
      exact ⟨n, hn, h1, h2⟩
    · intro n hn hpb hbr
      obtain ⟨m, hm, h1, h2⟩ := Set.mem_iUnion₂.mp (hsub ⟨hpb, hbr⟩)
      exact ⟨m, hm, h1, h2⟩
  · rintro ⟨⟨n₀, hn₀, ha₀, hb₀⟩, hstep⟩
    by_contra hnot
    let U : Set ℝ := ⋃ n < N, Set.Ioo (a n) (b n)
    let T : Set ℝ := Set.Icc p r \ U
    have hTne : T.Nonempty := Set.not_subset.mp hnot
    have hUopen : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo
    have hTclosed : IsClosed T := isClosed_Icc.sdiff hUopen
    have hTbdd : BddBelow T := ⟨p, fun _ hx ↦ hx.1.1⟩
    let y := sInf T
    have hyT : y ∈ T := hTclosed.csInf_mem hTne hTbdd
    have hyp : p < y := lt_of_le_of_ne hyT.1.1 fun hEq ↦
      hyT.2 (hEq ▸ Set.mem_iUnion₂.mpr ⟨n₀, hn₀, ha₀, hb₀⟩)
    have hleft : ∀ z ∈ Set.Ico p y, z ∈ U := fun z ⟨hpz, hzy⟩ ↦ by
      by_contra hzU
      exact not_lt_of_ge (csInf_le hTbdd ⟨⟨hpz, hzy.le.trans hyT.1.2⟩, hzU⟩) hzy
    let z : ℕ → ℝ := fun k ↦ max p (y - (y - p) / ((k : ℝ) + 2))
    have hzmem : ∀ k : ℕ, z k ∈ Set.Ico p y := fun k ↦ by
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt : y - (y - p) / ((k : ℝ) + 2) < y := by
        linarith [div_pos (sub_pos.mpr hyp) hkpos]
      exact ⟨le_max_left _ _, max_lt hyp hlt⟩
    choose idx hidxN hidx using fun k : ℕ ↦ Set.mem_iUnion₂.mp (hleft (z k) (hzmem k))
    obtain ⟨m, hmInf⟩ := Finite.exists_infinite_fiber
      (fun k : ℕ ↦ (⟨idx k, hidxN k⟩ : Fin N))
    have hmk : ∀ K : ℕ, ∃ k ≥ K, idx k = m.1 := fun K ↦ by
      have hset : ({k : ℕ | (⟨idx k, hidxN k⟩ : Fin N) = m} \ ↑(Finset.range K)).Nonempty :=
        ((Set.infinite_coe_iff.mp hmInf).sdiff (Finset.finite_toSet (Finset.range K))).nonempty
      obtain ⟨k, hk1, hk2⟩ := hset
      exact ⟨k, not_lt.mp (by simpa using hk2), congrArg Fin.val hk1⟩
    have hzm : ∀ ε > 0, ∃ k : ℕ, y - ε < z k ∧ z k < y ∧ idx k = m.1 := fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt ((y - p) / ε)
      obtain ⟨k, hkK, hkm⟩ := hmk K
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hkgt : (y - p) / ε < (k : ℝ) + 2 :=
        lt_of_lt_of_le hK (by linarith [show (K : ℝ) ≤ k from Nat.cast_le.mpr hkK])
      have hdiv : (y - p) / ((k : ℝ) + 2) < ε :=
        (div_lt_comm₀ hε hkpos).mp hkgt
      exact ⟨k, lt_max_of_lt_right (by linarith), (hzmem k).2, hkm⟩
    have hma : a m.1 < y := by
      obtain ⟨k, _, hzy, hkm⟩ := hzm 1 zero_lt_one
      exact (hkm ▸ (hidx k).1).trans hzy
    have hybm : y ≤ b m.1 := by
      by_contra! hgt
      obtain ⟨k, hzy, _, hkm⟩ := hzm (y - b m.1) (sub_pos.mpr hgt)
      have := hkm ▸ (hidx k).2
      linarith
    have hybEq : y = b m.1 := le_antisymm hybm <| le_of_not_gt fun hlt ↦
      hyT.2 (Set.mem_iUnion₂.mpr ⟨m.1, m.2, hma, hlt⟩)
    obtain ⟨m', hm', hm'a, hm'b⟩ :=
      hstep m.1 m.2 (hybEq ▸ hyT.1.1) (hybEq ▸ hyT.1.2)
    exact hyT.2 (Set.mem_iUnion₂.mpr ⟨m', hm', hybEq ▸ hm'a, hybEq ▸ hm'b⟩)

/-- **Internal Heine–Borel lower bound**: any interval sequence `f ∈ M` covering `[p, q] ∩ R_M`
has total length at least `q - p`. -/
theorem le_zfIntervalSeqLength_of_cover_closedInterval {M : ZFClass.{u}} (hM : M.IsZFModel)
    {p q : ℝ} (_hpq : p ≤ q) (hp : realToZFSet.{u} p ∈ M) (hq : realToZFSet.{u} q ∈ M)
    {f : ZFSet.{u}} (hcov : IsZFIntervalCover M (zfClosedInterval M p q) f) :
    ENNReal.ofReal (q - p) ≤ zfIntervalSeqLength M f := by
  by_contra! hlt
  let a : ℕ → ℝ := fun n ↦ (zfIntervalEndpoints M f n).1
  let b : ℕ → ℝ := fun n ↦ (zfIntervalEndpoints M f n).2
  let U : Set ℝ := ⋃ n : ℕ, Set.Ioo (a n) (b n)
  let K : Set ℝ := Set.Icc p q \ U
  have hvolU : MeasureTheory.volume U ≤ zfIntervalSeqLength M f := by
    calc MeasureTheory.volume U
        ≤ ∑' n : ℕ, MeasureTheory.volume (Set.Ioo (a n) (b n)) := MeasureTheory.measure_iUnion_le _
      _ = zfIntervalSeqLength M f := by simp [Real.volume_Ioo, zfIntervalSeqLength_def,
          zfIntervalTermLen_def, a, b]
  have hvolK : MeasureTheory.volume U < MeasureTheory.volume (Set.Icc p q) := by
    rw [Real.volume_Icc]; exact hvolU.trans_lt hlt
  have hKne : K.Nonempty := by
    by_contra hKempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hKempty
    exact not_lt_of_ge (MeasureTheory.measure_mono hKempty) hvolK
  have hUopen : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hKclosed : IsClosed K := isClosed_Icc.sdiff hUopen
  have hKbdd : BddBelow K := ⟨p, fun _ hx ↦ hx.1.1⟩
  let x₀ : ℝ := sInf K
  have hx₀K : x₀ ∈ K := hKclosed.csInf_mem hKne hKbdd
  have hx₀_iff : ∀ r : ℚ, (r : ℝ) < x₀ ↔
      (r : ℝ) < p ∨ (p ≤ (r : ℝ) ∧ (r : ℝ) < q ∧
        ∃ N : ℕ, Set.Icc p (r : ℝ) ⊆ ⋃ n < N, Set.Ioo (a n) (b n)) := fun r ↦ by
    constructor
    · intro hrx
      by_cases hrp : (r : ℝ) < p
      · exact Or.inl hrp
      · have hpr : p ≤ (r : ℝ) := not_lt.mp hrp
        refine Or.inr ⟨hpr, hrx.trans_le hx₀K.1.2, ?_⟩
        have hsub : Set.Icc p (r : ℝ) ⊆ U := fun y ⟨hpy, hyr⟩ ↦ by
          by_contra hyU
          exact not_lt_of_ge (csInf_le hKbdd ⟨⟨hpy, hyr.trans hrx.le |>.trans hx₀K.1.2⟩, hyU⟩)
            (hyr.trans_lt hrx)
        obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun n ↦ Set.Ioo (a n) (b n))
          (fun _ ↦ isOpen_Ioo) hsub
        refine ⟨(s.sup id) + 1, fun y hy ↦ ?_⟩
        obtain ⟨n, hns, hyn⟩ := Set.mem_iUnion₂.mp (hs hy)
        exact Set.mem_iUnion₂.mpr ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hns), hyn⟩
    · rintro (hrp | ⟨_, _, N, hsub⟩)
      · exact hrp.trans_le hx₀K.1.1
      · by_contra! hx₀r
        have hmemU : x₀ ∈ U := by
          obtain ⟨n, _, hxn⟩ := Set.mem_iUnion₂.mp (hsub ⟨hx₀K.1.1, hx₀r⟩)
          exact Set.mem_iUnion.mpr ⟨n, hxn⟩
        exact hx₀K.2 hmemU
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have hfcM := fracCodeSet_mem hrud; have hltM := fracLtSet_mem hM
  obtain ⟨_, hfcovSeq, hfcovMem⟩ := isZFIntervalCover_iff.mp hcov
  have hfM := (isZFIntervalSeq_iff.mp hfcovSeq).1
  let pCut := realToZFSet.{u} p; let qCut := realToZFSet.{u} q
  have hpR := realToZFSet_mem_realsZF_iff.mpr hp
  have hqR := realToZFSet_mem_realsZF_iff.mpr hq
  let P : ZFSet.{u} → Prop := fun w ↦ w ∈ pCut ∨
    (w ∉ pCut ∧ w ∈ qCut ∧ ∃ N ∈ ZFSet.omega,
      (∃ n ∈ N, ∃ an ∈ realsZF M, ∃ bn ∈ realsZF M,
        ZFSet.pair n (ZFSet.pair an bn) ∈ f ∧
        (∃ z ∈ pCut, z ∉ an) ∧ (∃ z ∈ bn, z ∉ pCut)) ∧
      (∀ n ∈ N, ∀ an ∈ realsZF M, ∀ bn ∈ realsZF M,
        ZFSet.pair n (ZFSet.pair an bn) ∈ f →
        pCut ⊆ bn → (∀ z ∈ bn, ZFSet.pair z w ∈ fracLtSet) →
        ∃ m ∈ N, ∃ am ∈ realsZF M, ∃ bm ∈ realsZF M,
          ZFSet.pair m (ZFSet.pair am bm) ∈ f ∧
          (∃ z ∈ bn, z ∉ am) ∧ (∃ z ∈ bm, z ∉ bn)))
  have hx₀Eq : realToZFSet.{u} x₀ = fracCodeSet.sep P := by
    ext w; rw [mem_realToZFSet_iff, ZFSet.mem_sep]
    refine and_congr_right fun hw ↦ ?_
    have hrx := hx₀_iff (decodeFrac w)
    rw [hrx]
    have hw_p : (decodeFrac w : ℝ) < p ↔ w ∈ pCut := by
      rw [mem_realToZFSet_iff]; exact ⟨fun h ↦ ⟨hw, h⟩, fun h ↦ h.2⟩
    have hp_le : p ≤ (decodeFrac w : ℝ) ↔ w ∉ pCut := by rw [← not_lt, hw_p]
    have hw_q : (decodeFrac w : ℝ) < q ↔ w ∈ qCut := by
      rw [mem_realToZFSet_iff]; exact ⟨fun h ↦ ⟨hw, h⟩, fun h ↦ h.2⟩
    rw [hw_p, hp_le, hw_q]
    refine or_congr_right (and_congr_right fun hpr ↦ and_congr_right fun _ ↦ ?_)
    have hpr' : p ≤ (decodeFrac w : ℝ) := not_lt.mp (fun hlt' ↦ hpr (hw_p.mp hlt'))
    constructor
    · rintro ⟨N, hsub⟩
      obtain ⟨hstart, hstep⟩ := (icc_subset_iUnion_lt_iff hpr' N a b).mp hsub
      refine ⟨natZF N, mem_omega_iff_exists_natZF.mpr ⟨N, rfl⟩, ?_, ?_⟩
      · obtain ⟨n, hn, han, hbn⟩ := hstart
        obtain ⟨an, hanR, bn, hbnR, hmem, hend⟩ := exists_pair_mem_of_isZFIntervalSeq hfcovSeq n
        have han' : zfToReal M an < p := by simpa [a, hend] using han
        have hbn' : p < zfToReal M bn := by simpa [b, hend] using hbn
        rw [← zfToReal_realToZFSet hp, zfToReal_lt_iff hanR hpR] at han'
        rw [← zfToReal_realToZFSet hp, zfToReal_lt_iff hpR hbnR] at hbn'
        exact ⟨natZF n, mem_natZF_iff.mpr hn, an, hanR, bn, hbnR, hmem, han', hbn'⟩
      · intro xn hxn an hanR bn hbnR hmem hpbn hbnw
        obtain ⟨n, hn, rfl⟩ := mem_natZF_exists hxn
        have hend := zfIntervalEndpoints_eq hfcovSeq hanR hbnR hmem
        have hpb' : p ≤ b n := by
          simpa [b, hend, zfToReal_realToZFSet hp] using (zfToReal_le_iff hpR hbnR).mpr hpbn
        have hbr' : b n ≤ (decodeFrac w : ℝ) := by
          simpa [b, hend] using (zfToReal_le_decodeFrac_iff hbnR hw).mpr hbnw
        obtain ⟨m, hm, ham, hbm⟩ := hstep n hn hpb' hbr'
        obtain ⟨am, hamR, bm, hbmR, hmem', hend'⟩ :=
          exists_pair_mem_of_isZFIntervalSeq hfcovSeq m
        have ham'' : zfToReal M am < zfToReal M bn := by simpa [a, b, hend, hend'] using ham
        have hbm'' : zfToReal M bn < zfToReal M bm := by simpa [b, hend, hend'] using hbm
        rw [zfToReal_lt_iff hamR hbnR] at ham''
        rw [zfToReal_lt_iff hbnR hbmR] at hbm''
        exact ⟨natZF m, mem_natZF_iff.mpr hm, am, hamR, bm, hbmR, hmem', ham'', hbm''⟩
    · rintro ⟨xN, hxN, ⟨xn₀, hxn₀, an₀, han₀R, bn₀, hbn₀R, hmem₀, han₀, hbn₀⟩, hstep⟩
      obtain ⟨N, rfl⟩ := mem_omega_iff_exists_natZF.mp hxN
      refine ⟨N, (icc_subset_iUnion_lt_iff hpr' N a b).mpr ⟨?_, ?_⟩⟩
      · obtain ⟨n₀, hn₀, rfl⟩ := mem_natZF_exists hxn₀
        have hend₀ := zfIntervalEndpoints_eq hfcovSeq han₀R hbn₀R hmem₀
        refine ⟨n₀, hn₀, ?_, ?_⟩
        · have := (zfToReal_lt_iff han₀R hpR).mpr han₀
          simpa [a, hend₀, zfToReal_realToZFSet hp] using this
        · have := (zfToReal_lt_iff hpR hbn₀R).mpr hbn₀
          simpa [b, hend₀, zfToReal_realToZFSet hp] using this
      · intro n hn hpb hbr
        obtain ⟨an, hanR, bn, hbnR, hmem, hend⟩ := exists_pair_mem_of_isZFIntervalSeq hfcovSeq n
        have hpbn : pCut ⊆ bn := (zfToReal_le_iff hpR hbnR).mp
          (by simpa [b, hend, zfToReal_realToZFSet hp] using hpb)
        have hbnw : ∀ z ∈ bn, ZFSet.pair z w ∈ fracLtSet :=
          (zfToReal_le_decodeFrac_iff hbnR hw).mp (by simpa [b, hend] using hbr)
        obtain ⟨xm, hxm, am, hamR, bm, hbmR, hmem', ham, hbm⟩ :=
          hstep (natZF n) (mem_natZF_iff.mpr hn) an hanR bn hbnR hmem hpbn hbnw
        obtain ⟨m, hm, rfl⟩ := mem_natZF_exists hxm
        have hend' := zfIntervalEndpoints_eq hfcovSeq hamR hbmR hmem'
        refine ⟨m, hm, ?_, ?_⟩
        · have := (zfToReal_lt_iff hamR hbnR).mpr ham
          simpa [a, b, hend, hend'] using this
        · have := (zfToReal_lt_iff hbnR hbmR).mpr hbm
          simpa [b, hend, hend'] using this
  have hx₀M : realToZFSet.{u} x₀ ∈ M := by
    rw [hx₀Eq]; refine hrSep_mem hM hfcM ?_
    have hstart : ZFClass.IsDef M 2 (fun ys ↦
        ∃ n ∈ (ys 0).1, ∃ an ∈ realsZF M, ∃ bn ∈ realsZF M,
          ZFSet.pair n (ZFSet.pair an bn) ∈ f ∧
          (∃ z ∈ pCut, z ∉ an) ∧ (∃ z ∈ bn, z ∉ pCut)) :=
      (hrVar 0).bex htr <| (hrConst hrM).bex htr <| (hrConst hrM).bex htr <|
        (((hrVar 2).pair hM ((hrVar 1).pair hM (hrVar 0))).mem (hrConst hfM)).and <|
        ((hrConst hp).bex htr ((hrVar 0).mem (hrVar 2)).not).and
          ((hrVar 0).bex htr ((hrVar 0).mem (hrConst hp)).not)
    have hstep : ZFClass.IsDef M 2 (fun ys ↦
        ∀ n ∈ (ys 0).1, ∀ an ∈ realsZF M, ∀ bn ∈ realsZF M,
          ZFSet.pair n (ZFSet.pair an bn) ∈ f →
          pCut ⊆ bn → (∀ z ∈ bn, ZFSet.pair z (ys 1).1 ∈ fracLtSet) →
          ∃ m ∈ (ys 0).1, ∃ am ∈ realsZF M, ∃ bm ∈ realsZF M,
            ZFSet.pair m (ZFSet.pair am bm) ∈ f ∧
            (∃ z ∈ bn, z ∉ am) ∧ (∃ z ∈ bm, z ∉ bn)) := by
      refine (hrVar 0).ball htr <| (hrConst hrM).ball htr <| (hrConst hrM).ball htr ?_
      refine (((hrVar 2).pair hM ((hrVar 1).pair hM (hrVar 0))).mem (hrConst hfM)).imp ?_
      refine ((hrConst hp).sub hM (hrVar 0)).imp ?_
      refine ((hrVar 0).ball htr (((hrVar 0).pair hM (hrVar 5)).mem (hrConst hltM))).imp ?_
      exact (hrVar 3).bex htr <| (hrConst hrM).bex htr <| (hrConst hrM).bex htr <|
        (((hrVar 2).pair hM ((hrVar 1).pair hM (hrVar 0))).mem (hrConst hfM)).and <|
        ((hrVar 3).bex htr ((hrVar 0).mem (hrVar 2)).not).and
          ((hrVar 0).bex htr ((hrVar 0).mem (hrVar 4)).not)
    exact ((hrVar 0).mem (hrConst hp)).or <|
      ((hrVar 0).mem (hrConst hp)).not.and <| ((hrVar 0).mem (hrConst hq)).and <|
        (hrConst hωM).bex htr (hstart.and hstep)
  have hx₀Cov : realToZFSet.{u} x₀ ∈ zfClosedInterval M p q :=
    mem_zfClosedInterval_iff.mpr ⟨realToZFSet_mem_realsZF_iff.mpr hx₀M,
      by rw [zfToReal_realToZFSet hx₀M]; exact hx₀K.1⟩
  obtain ⟨n, hn⟩ := hfcovMem _ hx₀Cov
  rw [zfToReal_realToZFSet hx₀M] at hn
  exact hx₀K.2 (Set.mem_iUnion.mpr ⟨n, hn⟩)

theorem zfLebesgueOuterMeasure_zfOpenInterval {M : ZFClass.{u}} (hM : M.IsZFModel) {a b : ℝ}
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) :
    zfLebesgueOuterMeasure M (zfOpenInterval M a b) = ENNReal.ofReal (b - a) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, _, hlen, hcov⟩ := singleIntervalSeq_exists hM ha hb
    rw [zfLebesgueOuterMeasure_def]
    exact (iInf₂_le f hcov).trans_eq hlen
  · by_cases hab : b ≤ a
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab)]; exact zero_le
    · have hab' : a < b := lt_of_not_ge hab
      rw [zfLebesgueOuterMeasure_def]
      refine le_iInf₂ fun f hcov ↦ ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show a < min ((a + b) / 2) (a + (ε : ℝ) / 2) by
        refine lt_min (by linarith) ?_
        linarith [show (0 : ℝ) < (ε : ℝ) from hε])
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max ((a + b) / 2) (b - (ε : ℝ) / 2) < b by
        refine max_lt (by linarith) ?_
        linarith [show (0 : ℝ) < (ε : ℝ) from hε])
      have hpq : (p : ℝ) ≤ q :=
        hp2.le.trans ((min_le_left _ _).trans ((le_max_left _ _).trans hq1.le))
      have hsub : zfClosedInterval M p q ⊆ zfOpenInterval M a b := fun u hu ↦ by
        obtain ⟨huR, hpu, huq⟩ := mem_zfClosedInterval_iff.mp hu
        exact mem_zfOpenInterval_iff.mpr ⟨huR, hp1.trans_le hpu, huq.trans_lt hq2⟩
      obtain ⟨_, hfSeq, hfMem⟩ := isZFIntervalCover_iff.mp hcov
      have hcov' : IsZFIntervalCover M (zfClosedInterval M p q) f :=
        isZFIntervalCover_iff.mpr
          ⟨zfClosedInterval_sub_realsZF, hfSeq, fun u hu ↦ hfMem u (hsub hu)⟩
      have hbd := le_zfIntervalSeqLength_of_cover_closedInterval hM hpq
        (realToZFSet_ratCast_mem hM p) (realToZFSet_ratCast_mem hM q) hcov'
      have hdiff : b - a ≤ ((q : ℝ) - p) + ε := by
        have hpa : (p : ℝ) < a + (ε : ℝ) / 2 := hp2.trans_le (min_le_right _ _)
        have hqb : b - (ε : ℝ) / 2 < q := (le_max_right _ _).trans_lt hq1
        linarith
      calc ENNReal.ofReal (b - a)
          ≤ ENNReal.ofReal (((q : ℝ) - p) + ε) := ENNReal.ofReal_le_ofReal hdiff
        _ = ENNReal.ofReal ((q : ℝ) - p) + ENNReal.ofReal ε :=
            ENNReal.ofReal_add (sub_nonneg.mpr hpq) (NNReal.coe_nonneg ε)
        _ ≤ zfIntervalSeqLength M f + ε := by gcongr; simp

theorem zfLebesgueMeasure_zfOpenInterval {M : ZFClass.{u}} (hM : M.IsZFModel) {a b : ℝ}
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) :
    zfLebesgueMeasure M (zfOpenInterval M a b) = ENNReal.ofReal (b - a) := by
  rw [zfLebesgueMeasure_def]
  refine le_antisymm (iSup_le fun N ↦ ?_) ?_
  · calc zfLebesgueOuterMeasure M (zfOpenInterval M a b ∩ zfOpenInterval M (-(N : ℝ)) N)
        ≤ zfLebesgueOuterMeasure M (zfOpenInterval M a b) :=
          zfLebesgueOuterMeasure_mono fun _ h ↦ (ZFSet.mem_inter.mp h).1
      _ = ENNReal.ofReal (b - a) := zfLebesgueOuterMeasure_zfOpenInterval hM ha hb
  · by_cases hab : b ≤ a
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab)]; exact zero_le
    · obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
      have haN : -(N : ℝ) ≤ a := by linarith [abs_le.mp ((le_max_left |a| |b|).trans hN.le)]
      have hbN : b ≤ N := (le_abs_self b).trans ((le_max_right |a| |b|).trans hN.le)
      have hsub : zfOpenInterval M a b ⊆ zfOpenInterval M a b ∩ zfOpenInterval M (-(N : ℝ)) N :=
        fun u hu ↦ by
          obtain ⟨huR, hua, hub⟩ := mem_zfOpenInterval_iff.mp hu
          exact ZFSet.mem_inter.mpr ⟨hu, mem_zfOpenInterval_iff.mpr
            ⟨huR, haN.trans_lt hua, hub.trans_le hbN⟩⟩
      calc ENNReal.ofReal (b - a)
          = zfLebesgueOuterMeasure M (zfOpenInterval M a b) :=
            (zfLebesgueOuterMeasure_zfOpenInterval hM ha hb).symm
        _ ≤ zfLebesgueOuterMeasure M (zfOpenInterval M a b ∩ zfOpenInterval M (-(N : ℝ)) N) :=
            zfLebesgueOuterMeasure_mono hsub
        _ ≤ ⨆ n : ℕ,
              zfLebesgueOuterMeasure M (zfOpenInterval M a b ∩ zfOpenInterval M (-(n : ℝ)) n) :=
            le_iSup (fun n : ℕ ↦
              zfLebesgueOuterMeasure M (zfOpenInterval M a b ∩ zfOpenInterval M (-(n : ℝ)) n)) N

/-- Non-vacuity witness inside any `M.IsZFModel`: `(0, 1)` in `M` is Carathéodory measurable. -/
theorem isZFLebesgueMeasurable_zfOpenInterval_zero_one {M : ZFClass.{u}} (hM : M.IsZFModel) :
    IsZFLebesgueMeasurable M (zfOpenInterval M 0 1) :=
  zfOpenInterval_isZFLebesgueMeasurable hM
    (by simpa using realToZFSet_ratCast_mem hM 0) (by simpa using realToZFSet_ratCast_mem hM 1)

/-- Non-vacuity witness inside any `M.IsZFModel`: `(0, 1)` in `M` has measure `1`. -/
theorem zfLebesgueMeasure_zfOpenInterval_zero_one {M : ZFClass.{u}} (hM : M.IsZFModel) :
    zfLebesgueMeasure M (zfOpenInterval M 0 1) = 1 := by
  rw [zfLebesgueMeasure_zfOpenInterval hM
    (by simpa using realToZFSet_ratCast_mem hM 0) (by simpa using realToZFSet_ratCast_mem hM 1)]
  norm_num

/-! ### 2. Internal Steinhaus and Herrlich–Rhineghost Theorem in `M` -/

private lemma shiftClampLeft_isDef {M : ZFClass.{u}} (hM : M.IsZFModel) {t : ℝ}
    (ht : realToZFSet.{u} t ∈ M) :
    ZFClass.IsDef M 2 fun xs ↦ ∃ ct ∈ realsZF M,
      ZFSet.pair (ZFSet.pair (xs 1).1 (realToZFSet.{u} t)) ct ∈ realAddSet M ∧
      (((xs 1).1 ⊆ ct ∧ (xs 0).1 = (xs 1).1) ∨ (¬ (xs 1).1 ⊆ ct ∧ (xs 0).1 = ct)) := by
  have htr := hM.isTransitiveClass
  exact (hrConst (realsZF_mem hM)).bex htr <|
    ((((hrVar 2).pair hM (hrConst ht)).pair hM (hrVar 0)).mem
        (hrConst (realAddSet_mem hM))).and <|
      (((hrVar 2).sub hM (hrVar 0)).and ((hrVar 1).eq (hrVar 2))).or
        (((hrVar 2).sub hM (hrVar 0)).not.and ((hrVar 1).eq (hrVar 0)))

private lemma shiftClampRight_isDef {M : ZFClass.{u}} (hM : M.IsZFModel) {t : ℝ}
    (ht : realToZFSet.{u} t ∈ M) :
    ZFClass.IsDef M 2 fun xs ↦ ∃ dt ∈ realsZF M,
      ZFSet.pair (ZFSet.pair (xs 1).1 (realToZFSet.{u} t)) dt ∈ realAddSet M ∧
      (((xs 1).1 ⊆ dt ∧ (xs 0).1 = dt) ∨ (¬ (xs 1).1 ⊆ dt ∧ (xs 0).1 = (xs 1).1)) := by
  have htr := hM.isTransitiveClass
  exact (hrConst (realsZF_mem hM)).bex htr <|
    ((((hrVar 2).pair hM (hrConst ht)).pair hM (hrVar 0)).mem
        (hrConst (realAddSet_mem hM))).and <|
      (((hrVar 2).sub hM (hrVar 0)).and ((hrVar 1).eq (hrVar 0))).or
        (((hrVar 2).sub hM (hrVar 0)).not.and ((hrVar 1).eq (hrVar 2)))

private lemma mergeCD_isDef {M : ZFClass.{u}} (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hfM : f ∈ M) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    ZFClass.IsDef M 4 fun xs ↦ ∃ c' ∈ realsZF M, ∃ d' ∈ realsZF M,
      (xs 3).1 = ZFSet.pair (xs 2).1 (ZFSet.pair c' d') ∧
      ZFSet.pair (xs 2).1 (ZFSet.pair (xs 1).1 (xs 0).1) ∈ f ∧
      (∃ ct ∈ realsZF M,
        ZFSet.pair (ZFSet.pair (xs 1).1 (realToZFSet.{u} t)) ct ∈ realAddSet M ∧
        (((xs 1).1 ⊆ ct ∧ c' = (xs 1).1) ∨ (¬ (xs 1).1 ⊆ ct ∧ c' = ct))) ∧
      (∃ dt ∈ realsZF M,
        ZFSet.pair (ZFSet.pair (xs 0).1 (realToZFSet.{u} t)) dt ∈ realAddSet M ∧
        (((xs 0).1 ⊆ dt ∧ d' = dt) ∨ (¬ (xs 0).1 ⊆ dt ∧ d' = (xs 0).1))) := by
  have htr := hM.isTransitiveClass; have hrM := realsZF_mem hM
  refine (hrConst hrM).bex htr <| (hrConst hrM).bex htr ?_
  -- indices: 0:d', 1:c', 2:d(old 0), 3:c(old 1), 4:n(old 2), 5:np(old 3)
  exact ((hrVar 5).eq ((hrVar 4).pair hM ((hrVar 1).pair hM (hrVar 0)))).and <|
    (((hrVar 4).pair hM ((hrVar 3).pair hM (hrVar 2))).mem (hrConst hfM)).and <|
    ((shiftClampLeft_isDef hM ht).relabel ![1, 3]).and
      ((shiftClampRight_isDef hM ht).relabel ![0, 2])

private lemma mergeAt_isDef {M : ZFClass.{u}} (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hfM : f ∈ M) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    ZFClass.IsDef M 2 fun xs ↦ ∃ c ∈ realsZF M, ∃ d ∈ realsZF M, ∃ c' ∈ realsZF M,
      ∃ d' ∈ realsZF M,
        (xs 1).1 = ZFSet.pair (xs 0).1 (ZFSet.pair c' d') ∧
        ZFSet.pair (xs 0).1 (ZFSet.pair c d) ∈ f ∧
        (∃ ct ∈ realsZF M,
          ZFSet.pair (ZFSet.pair c (realToZFSet.{u} t)) ct ∈ realAddSet M ∧
          ((c ⊆ ct ∧ c' = c) ∨ (¬ c ⊆ ct ∧ c' = ct))) ∧
        (∃ dt ∈ realsZF M,
          ZFSet.pair (ZFSet.pair d (realToZFSet.{u} t)) dt ∈ realAddSet M ∧
          ((d ⊆ dt ∧ d' = dt) ∨ (¬ d ⊆ dt ∧ d' = d))) := by
  have htr := hM.isTransitiveClass; have hrM := realsZF_mem hM
  refine (hrConst hrM).bex htr <| (hrConst hrM).bex htr ?_
  exact (mergeCD_isDef hM hfM ht).congr fun _ ↦ Iff.rfl

private lemma mergeSeq_exists {M : ZFClass.{u}} (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) (K : ℕ) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    ∃ g, IsZFIntervalSeq M g ∧
      zfIntervalSeqLength M g ≤
        (∑ n ∈ Finset.range K, zfIntervalTermLen M f n) +
          (K : ℝ≥0∞) * ENNReal.ofReal |t| ∧
      (∀ u ∈ realsZF M,
        (∃ n < K, (zfIntervalEndpoints M f n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M f n).2) →
        ∃ n : ℕ, (zfIntervalEndpoints M g n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M g n).2) ∧
      (∀ u ∈ realsZF M,
        (∃ n < K, (zfIntervalEndpoints M f n).1 + t < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M f n).2 + t) →
        ∃ n : ℕ, (zfIntervalEndpoints M g n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M g n).2) := by
  classical
  have hf' := isZFIntervalSeq_iff.mp hf
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have hKM : natZF.{u} K ∈ M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨K, rfl⟩)
  have hz0 : realToZFSet.{u} 0 ∈ M := by simpa using realToZFSet_ratCast_mem hM 0
  have hz0R := realToZFSet_mem_realsZF_iff.mpr hz0
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  let g : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ n ∈ ZFSet.omega,
      (n ∈ natZF K ∧ ∃ c ∈ realsZF M, ∃ d ∈ realsZF M, ∃ c' ∈ realsZF M, ∃ d' ∈ realsZF M,
        np = ZFSet.pair n (ZFSet.pair c' d') ∧ ZFSet.pair n (ZFSet.pair c d) ∈ f ∧
        (∃ ct ∈ realsZF M,
          ZFSet.pair (ZFSet.pair c (realToZFSet.{u} t)) ct ∈ realAddSet M ∧
          ((c ⊆ ct ∧ c' = c) ∨ (¬ c ⊆ ct ∧ c' = ct))) ∧
        (∃ dt ∈ realsZF M,
          ZFSet.pair (ZFSet.pair d (realToZFSet.{u} t)) dt ∈ realAddSet M ∧
          ((d ⊆ dt ∧ d' = dt) ∨ (¬ d ⊆ dt ∧ d' = d)))) ∨
      (n ∉ natZF K ∧ np = ZFSet.pair n (ZFSet.pair (realToZFSet.{u} 0) (realToZFSet.{u} 0)))
  have hgM : g ∈ M := hrSep_mem hM hdomM <|
    (hrConst hωM).bex htr <|
      (((hrVar 0).mem (hrConst hKM)).and (mergeAt_isDef hM hf'.1 ht)).or
      (((hrVar 0).mem (hrConst hKM)).not.and <|
        (hrVar 1).eq ((hrVar 0).pair hM ((hrConst hz0).pair hM (hrConst hz0))))
  have hfunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) g := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    by_cases hn : n < K
    · obtain ⟨c, hcR, d, hdR, hmem, _⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
      let ct := realToZFSet.{u} (zfToReal M c + t)
      let dt := realToZFSet.{u} (zfToReal M d + t)
      have hctM := realToZFSet_add_mem hM (zfToReal_mem_M hcR) ht
      have hdtM := realToZFSet_add_mem hM (zfToReal_mem_M hdR) ht
      have hctR := realToZFSet_mem_realsZF_iff.mpr hctM
      have hdtR := realToZFSet_mem_realsZF_iff.mpr hdtM
      let c' := if c ⊆ ct then c else ct
      let d' := if d ⊆ dt then dt else d
      have hc'R : c' ∈ realsZF M := by dsimp [c']; split_ifs <;> assumption
      have hd'R : d' ∈ realsZF M := by dsimp [d']; split_ifs <;> assumption
      refine ⟨ZFSet.pair c' d', ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hx, ZFSet.pair_mem_prod.mpr ⟨hc'R, hd'R⟩⟩,
        natZF n, hx, Or.inl ⟨mem_natZF_iff.mpr hn, c, hcR, d, hdR, c', hc'R, d', hd'R, rfl, hmem,
          ⟨ct, hctR, by rw [← realToZFSet_zfToReal hcR]
                        exact (pair_mem_realAddSet_iff (zfToReal_mem_M hcR) ht hctM).mpr rfl,
            by by_cases h : c ⊆ ct <;> simp [c', h]⟩,
          ⟨dt, hdtR, by rw [← realToZFSet_zfToReal hdR]
                        exact (pair_mem_realAddSet_iff (zfToReal_mem_M hdR) ht hdtM).mpr rfl,
            by by_cases h : d ⊆ dt <;> simp [d', h]⟩⟩⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, xn, _, hcases⟩ := ZFSet.mem_sep.mp hy
      rcases hcases with ⟨_, c₁, _, d₁, _, c₁', _, d₁', _, hEq, hmem₁,
          ⟨ct₁, hct₁R, haddC, hc₁⟩, ⟨dt₁, hdt₁R, haddD, hd₁⟩⟩ | ⟨hnot, hEq⟩
      · obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
        have hpeq := (hf'.2.2 (natZF n) hx).unique (hnEq ▸ hmem₁) hmem
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
        have hct₁Eq : ct₁ = ct := by
          have := (pair_mem_realAddSet_iff (zfToReal_mem_M hcR) ht (zfToReal_mem_M hct₁R)).mp
          rw [realToZFSet_zfToReal hcR, realToZFSet_zfToReal hct₁R] at this
          rw [← realToZFSet_zfToReal hct₁R, ← this haddC]
        have hdt₁Eq : dt₁ = dt := by
          have := (pair_mem_realAddSet_iff (zfToReal_mem_M hdR) ht (zfToReal_mem_M hdt₁R)).mp
          rw [realToZFSet_zfToReal hdR, realToZFSet_zfToReal hdt₁R] at this
          rw [← realToZFSet_zfToReal hdt₁R, ← this haddD]
        subst hct₁Eq; subst hdt₁Eq
        have hc₁Eq : c₁' = c' := by rcases hc₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [c', h]
        have hd₁Eq : d₁' = d' := by rcases hd₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [d', h]
        rw [hc₁Eq, hd₁Eq]
      · rw [← (ZFSet.pair_injective hEq).1] at hnot
        exact absurd (mem_natZF_iff.mpr hn) hnot
    · refine ⟨ZFSet.pair (realToZFSet 0) (realToZFSet 0), ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.pair_mem_prod.mpr ⟨hz0R, hz0R⟩⟩,
          natZF n, hx, Or.inr ⟨fun hm ↦ hn (mem_natZF_iff.mp hm), rfl⟩⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, _, _, hcases⟩ := ZFSet.mem_sep.mp hy
      rcases hcases with ⟨hm, _, _, _, _, _, _, _, _, hEq, _⟩ | ⟨_, hEq⟩
      · exact absurd (mem_natZF_iff.mp ((ZFSet.pair_injective hEq).1 ▸ hm)) hn
      · exact (ZFSet.pair_injective hEq).2
  have hg : IsZFIntervalSeq M g := isZFIntervalSeq_iff.mpr ⟨hgM, hfunc⟩
  have hlt_end : ∀ n < K, zfIntervalEndpoints M g n =
      (min (zfIntervalEndpoints M f n).1 ((zfIntervalEndpoints M f n).1 + t),
       max (zfIntervalEndpoints M f n).2 ((zfIntervalEndpoints M f n).2 + t)) := fun n hn ↦ by
    obtain ⟨c, hcR, d, hdR, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
    let ct := realToZFSet.{u} (zfToReal M c + t)
    let dt := realToZFSet.{u} (zfToReal M d + t)
    have hctM := realToZFSet_add_mem hM (zfToReal_mem_M hcR) ht
    have hdtM := realToZFSet_add_mem hM (zfToReal_mem_M hdR) ht
    have hctR := realToZFSet_mem_realsZF_iff.mpr hctM
    have hdtR := realToZFSet_mem_realsZF_iff.mpr hdtM
    let c' := if c ⊆ ct then c else ct
    let d' := if d ⊆ dt then dt else d
    have hc'R : c' ∈ realsZF M := by dsimp [c']; split_ifs <;> assumption
    have hd'R : d' ∈ realsZF M := by dsimp [d']; split_ifs <;> assumption
    have hmem' : ZFSet.pair (natZF n) (ZFSet.pair c' d') ∈ g := ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        ZFSet.pair_mem_prod.mpr ⟨hc'R, hd'R⟩⟩,
        natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        Or.inl ⟨mem_natZF_iff.mpr hn, c, hcR, d, hdR, c', hc'R, d', hd'R, rfl, hmem,
          ⟨ct, hctR, by rw [← realToZFSet_zfToReal hcR]
                        exact (pair_mem_realAddSet_iff (zfToReal_mem_M hcR) ht hctM).mpr rfl,
            by by_cases h : c ⊆ ct <;> simp [c', h]⟩,
          ⟨dt, hdtR, by rw [← realToZFSet_zfToReal hdR]
                        exact (pair_mem_realAddSet_iff (zfToReal_mem_M hdR) ht hdtM).mpr rfl,
            by by_cases h : d ⊆ dt <;> simp [d', h]⟩⟩⟩
    rw [zfIntervalEndpoints_eq hg hc'R hd'R hmem', hEq]
    have hc_le : zfToReal M c ≤ zfToReal M c + t ↔ c ⊆ ct := by
      rw [← zfToReal_le_iff hcR hctR, zfToReal_realToZFSet hctM]
    have hd_le : zfToReal M d ≤ zfToReal M d + t ↔ d ⊆ dt := by
      rw [← zfToReal_le_iff hdR hdtR, zfToReal_realToZFSet hdtM]
    have hc'v : zfToReal M c' = min (zfToReal M c) (zfToReal M c + t) := by
      by_cases h : c ⊆ ct
      · simp [c', h, min_eq_left (hc_le.mpr h)]
      · simp [c', h, ct, zfToReal_realToZFSet hctM, min_eq_right
          (not_le.mp (fun (hl : zfToReal M c ≤ zfToReal M c + t) ↦ h (hc_le.mp hl))).le]
    have hd'v : zfToReal M d' = max (zfToReal M d) (zfToReal M d + t) := by
      by_cases h : d ⊆ dt
      · simp [d', h, dt, zfToReal_realToZFSet hdtM, max_eq_right (hd_le.mpr h)]
      · simp [d', h,
          max_eq_left (not_le.mp (fun (hl : zfToReal M d ≤ zfToReal M d + t) ↦ h (hd_le.mp hl))).le]
    rw [hc'v, hd'v]
  have hge_end : ∀ n : ℕ, K ≤ n → zfIntervalEndpoints M g n = (0, 0) := fun n hn ↦ by
    have hmem' : ZFSet.pair (natZF n) (ZFSet.pair (realToZFSet 0) (realToZFSet 0)) ∈ g :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        ZFSet.pair_mem_prod.mpr ⟨hz0R, hz0R⟩⟩, natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        Or.inr ⟨fun hm ↦ not_lt_of_ge hn (mem_natZF_iff.mp hm), rfl⟩⟩
    rw [zfIntervalEndpoints_eq hg hz0R hz0R hmem', zfToReal_realToZFSet hz0]
  have hlen : zfIntervalSeqLength M g ≤
      (∑ n ∈ Finset.range K, zfIntervalTermLen M f n) + (K : ℝ≥0∞) * ENNReal.ofReal |t| := by
    have hsum_eq : zfIntervalSeqLength M g = ∑ n ∈ Finset.range K, zfIntervalTermLen M g n := by
      rw [zfIntervalSeqLength_def, tsum_eq_sum (s := Finset.range K)]
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [zfIntervalTermLen_def, hge_end n hn, sub_self, ENNReal.ofReal_zero]
    rw [hsum_eq]
    have hterm : ∀ n ∈ Finset.range K,
        zfIntervalTermLen M g n ≤ zfIntervalTermLen M f n + ENNReal.ofReal |t| := fun n hn ↦ by
      rw [Finset.mem_range] at hn
      rw [zfIntervalTermLen_def, hlt_end n hn, zfIntervalTermLen_def]
      let a := (zfIntervalEndpoints M f n).1
      let b := (zfIntervalEndpoints M f n).2
      have hEq : max b (b + t) - min a (a + t) = (b - a) + |t| := by
        rcases le_total t 0 with ht0 | ht0
        · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos ht0]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg ht0]; ring
      change ENNReal.ofReal (max b (b + t) - min a (a + t)) ≤
        ENNReal.ofReal (b - a) + ENNReal.ofReal |t|
      rw [hEq]
      rcases le_total 0 (b - a) with hnonneg | hneg
      · rw [ENNReal.ofReal_add hnonneg (abs_nonneg t)]
      · rw [ENNReal.ofReal_of_nonpos hneg, zero_add]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ∑ n ∈ Finset.range K, zfIntervalTermLen M g n
        ≤ ∑ n ∈ Finset.range K, (zfIntervalTermLen M f n + ENNReal.ofReal |t|) :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.range K, zfIntervalTermLen M f n) + (K : ℝ≥0∞) * ENNReal.ofReal |t| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨g, hg, hlen, fun u _ ⟨n, hn, haₙ, hbₙ⟩ ↦ ⟨n, ?_⟩, fun u _ ⟨n, hn, haₙ, hbₙ⟩ ↦ ⟨n, ?_⟩⟩
  · rw [hlt_end n hn]; exact ⟨(min_le_left _ _).trans_lt haₙ, hbₙ.trans_le (le_max_left _ _)⟩
  · rw [hlt_end n hn]; exact ⟨(min_le_right _ _).trans_lt haₙ, hbₙ.trans_le (le_max_right _ _)⟩

private noncomputable def zfIntervalUnionFin (M : ZFClass.{u}) (f : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | K + 1 => zfIntervalUnionFin M f K ∪
      zfOpenInterval M (zfIntervalEndpoints M f K).1 (zfIntervalEndpoints M f K).2

private lemma mem_zfIntervalUnionFin_iff {M : ZFClass.{u}} {f : ZFSet.{u}} :
    ∀ {K : ℕ} {u : ZFSet.{u}}, u ∈ zfIntervalUnionFin M f K ↔
      u ∈ realsZF M ∧ ∃ n < K, (zfIntervalEndpoints M f n).1 < zfToReal M u ∧
        zfToReal M u < (zfIntervalEndpoints M f n).2
  | 0, _ => by simp [zfIntervalUnionFin]
  | K + 1, u => by
    rw [zfIntervalUnionFin, ZFSet.mem_union, mem_zfIntervalUnionFin_iff, mem_zfOpenInterval_iff]
    constructor
    · rintro (⟨huR, n, hn, h1, h2⟩ | ⟨huR, h1, h2⟩)
      · exact ⟨huR, n, Nat.lt_succ_of_lt hn, h1, h2⟩
      · exact ⟨huR, K, Nat.lt_succ_self K, h1, h2⟩
    · rintro ⟨huR, n, hn, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact Or.inl ⟨huR, n, hlt, h1, h2⟩
      · exact Or.inr ⟨huR, h1, h2⟩

private lemma isZFLebesgueMeasurable_zfIntervalUnionFin {M : ZFClass.{u}} (hM : M.IsZFModel)
    {f : ZFSet.{u}} (hf : IsZFIntervalSeq M f) :
    ∀ K : ℕ, IsZFLebesgueMeasurable M (zfIntervalUnionFin M f K)
  | 0 => isZFLebesgueMeasurable_iff.mpr
      ⟨hM.isRudimentaryClosed.empty_mem, fun _ h ↦ absurd h (ZFSet.notMem_empty _),
        fun T _ _ ↦ by
          change zfLebesgueOuterMeasure M T =
            zfLebesgueOuterMeasure M (T ∩ ∅) + zfLebesgueOuterMeasure M (T \ ∅)
          have h1 : T ∩ ∅ = ∅ := by ext; simp
          have h2 : T \ ∅ = T := by ext; simp
          rw [h1, h2, zfLebesgueOuterMeasure_empty hM, zero_add]⟩
  | K + 1 => by
    obtain ⟨a, haR, b, hbR, _, hend⟩ := exists_pair_mem_of_isZFIntervalSeq hf K
    have hI : IsZFLebesgueMeasurable M
        (zfOpenInterval M (zfIntervalEndpoints M f K).1 (zfIntervalEndpoints M f K).2) := by
      rw [hend]
      exact zfOpenInterval_isZFLebesgueMeasurable hM (zfToReal_mem_M haR) (zfToReal_mem_M hbR)
    exact (isZFLebesgueMeasurable_zfIntervalUnionFin hM hf K).union hM hI

/-- **Internal Herrlich–Rhineghost theorem in `M`**: any Carathéodory measurable subset `S` of
`realsZF M` with positive `zfLebesgueMeasure` contains `u, v ∈ S` with
`zfToReal M v - zfToReal M u ∈ ℚ + √2`. -/
theorem exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueMeasure_pos {M : ZFClass.{u}}
    (hM : M.IsZFModel) {S : ZFSet.{u}} (hSm : IsZFLebesgueMeasurable M S)
    (hpos : 0 < zfLebesgueMeasure M S) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ q : ℚ, zfToReal M v - zfToReal M u = (q : ℝ) + Real.sqrt 2 := by
  let hrud := hM.isRudimentaryClosed
  rw [zfLebesgueMeasure_def] at hpos
  obtain ⟨N, hNpos⟩ := lt_iSup_iff.mp hpos
  let I_N := zfOpenInterval M (-(N : ℝ)) (N : ℝ)
  have hINm : IsZFLebesgueMeasurable M I_N :=
    zfOpenInterval_isZFLebesgueMeasurable hM
      (by simpa using realToZFSet_ratCast_mem hM (-(N : ℚ)))
      (by simpa using realToZFSet_ratCast_mem hM (N : ℚ))
  let A := S ∩ I_N
  have hAm : IsZFLebesgueMeasurable M A := hSm.inter hM hINm
  have hAm' := isZFLebesgueMeasurable_iff.mp hAm
  have hAlt : zfLebesgueOuterMeasure M A < ⊤ := by
    calc zfLebesgueOuterMeasure M A
        ≤ zfLebesgueOuterMeasure M I_N :=
          zfLebesgueOuterMeasure_mono fun _ h ↦ (ZFSet.mem_inter.mp h).2
      _ = ENNReal.ofReal ((N : ℝ) - (-(N : ℝ))) :=
          zfLebesgueOuterMeasure_zfOpenInterval hM
            (by simpa using realToZFSet_ratCast_mem hM (-(N : ℚ)))
            (by simpa using realToZFSet_ratCast_mem hM (N : ℚ))
      _ < ⊤ := ENNReal.ofReal_lt_top
  let μ : ℝ := (zfLebesgueOuterMeasure M A).toReal
  have hμpos : 0 < μ := ENNReal.toReal_pos hNpos.ne' hAlt.ne
  have hμeq : zfLebesgueOuterMeasure M A = ENNReal.ofReal μ := (ENNReal.ofReal_toReal hAlt.ne).symm
  have hlt_cover : (⨅ f, ⨅ (_ : IsZFIntervalCover M A f), zfIntervalSeqLength M f) <
      ENNReal.ofReal ((5 / 4 : ℝ) * μ) := by
    rw [← zfLebesgueOuterMeasure_def, hμeq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  simp only [iInf_lt_iff] at hlt_cover
  obtain ⟨f, hfcov, hflen⟩ := hlt_cover
  have hfcov' := isZFIntervalCover_iff.mp hfcov
  have hsum_ne_top : zfIntervalSeqLength M f ≠ ⊤ := (hflen.trans ENNReal.ofReal_lt_top).ne
  have htail_tendsto := ENNReal.tendsto_sum_nat_add (fun n ↦ zfIntervalTermLen M f n)
    (by simpa [zfIntervalSeqLength_def] using hsum_ne_top)
  rw [ENNReal.tendsto_atTop_zero] at htail_tendsto
  obtain ⟨K, hK⟩ := htail_tendsto (ENNReal.ofReal (μ / 8))
    (ENNReal.ofReal_pos.mpr (by linarith))
  have hKlen : (∑' n : ℕ, zfIntervalTermLen M f (n + K)) < ENNReal.ofReal (μ / 4) :=
    (hK K le_rfl).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  let V := zfIntervalUnionFin M f K
  have hVm := isZFLebesgueMeasurable_zfIntervalUnionFin hM hfcov'.2.1 K
  let A' := A ∩ V
  have hA'm : IsZFLebesgueMeasurable M A' := hAm.inter hM hVm
  obtain ⟨hA'M, hA'sub, hA'car⟩ := isZFLebesgueMeasurable_iff.mp hA'm
  obtain ⟨fTail, hfTail, hfTailEnd, hfTailLen⟩ := zfTailSeq_exists hM hfcov'.2.1 K
  have hfTailCov : IsZFIntervalCover M (A \ V) fTail := isZFIntervalCover_iff.mpr <| by
    refine ⟨fun _ h ↦ hAm'.2.1 (ZFSet.mem_sdiff.mp h).1, hfTail, fun u hu ↦ ?_⟩
    obtain ⟨huA, huV⟩ := ZFSet.mem_sdiff.mp hu
    obtain ⟨n, haₙ, hbₙ⟩ := hfcov'.2.2 u huA
    have hge : K ≤ n := by
      by_contra! hn
      exact huV (mem_zfIntervalUnionFin_iff.mpr ⟨hAm'.2.1 huA, n, hn, haₙ, hbₙ⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact ⟨m, by rw [hfTailEnd m]; exact ⟨haₙ, hbₙ⟩⟩
  have hAV_le : zfLebesgueOuterMeasure M (A \ V) < ENNReal.ofReal (μ / 4) := by
    rw [zfLebesgueOuterMeasure_def]
    exact (iInf₂_le fTail hfTailCov).trans_lt (hfTailLen.symm ▸ hKlen)
  have hsubA : zfLebesgueOuterMeasure M A ≤
      zfLebesgueOuterMeasure M A' + zfLebesgueOuterMeasure M (A \ V) := by
    have hEq : A = A' ∪ (A \ V) := by
      ext x; simp only [A', ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]; tauto
    conv_lhs => rw [hEq]
    exact zfLebesgueOuterMeasure_union_le hM _ _
  have hA'_gt : ENNReal.ofReal ((3 / 4 : ℝ) * μ) < zfLebesgueOuterMeasure M A' := by
    by_contra! hle
    have hsum : zfLebesgueOuterMeasure M A <
        ENNReal.ofReal ((3 / 4 : ℝ) * μ) + ENNReal.ofReal (μ / 4) :=
      hsubA.trans_lt (ENNReal.add_lt_add_of_le_of_lt
        (hle.trans_lt ENNReal.ofReal_lt_top).ne hle hAV_le)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), show (3 / 4 : ℝ) * μ + μ / 4 = μ by ring,
      ← hμeq] at hsum
    exact lt_irrefl _ hsum
  let rad : ℝ := μ / (4 * ((K : ℝ) + 1))
  have hrad : 0 < rad := by positivity
  obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (show -Real.sqrt 2 - rad < -Real.sqrt 2 + rad by linarith)
  let t : ℝ := (q : ℝ) + Real.sqrt 2
  have ht_abs : |t| < rad := abs_lt.mpr ⟨by linarith, by linarith⟩
  have htM : realToZFSet.{u} t ∈ M :=
    realToZFSet_add_mem hM (realToZFSet_ratCast_mem hM q) (realToZFSet_sqrt_two_mem hM)
  let B := zfTranslate M A' t
  have hBM : B ∈ M := zfTranslate_mem hM hA'M hA'sub htM
  have hBsub : B ⊆ realsZF M := zfTranslate_sub_realsZF
  have hAB_disj_contra : (A' ∩ B).Nonempty := by
    by_contra hEmpty
    have hdisj : A' ∩ B = ∅ := by
      ext u; simp only [ZFSet.notMem_empty, iff_false]
      intro hu; exact hEmpty ⟨u, hu⟩
    let T := A' ∪ B
    have hTM : T ∈ M := hrud.union_mem hA'M hBM
    have hTsub : T ⊆ realsZF M := fun _ hx ↦
      (ZFSet.mem_union.mp hx).elim (fun h ↦ hA'sub h) (fun h ↦ hBsub h)
    have hTA' : T ∩ A' = A' := by
      ext x; simp only [T, ZFSet.mem_inter, ZFSet.mem_union]; tauto
    have hTcA' : T \ A' = B := by
      ext x; simp only [T, ZFSet.mem_sdiff, ZFSet.mem_union]
      refine ⟨fun ⟨hx, hn⟩ ↦ hx.resolve_left hn, fun hx ↦ ⟨Or.inr hx, fun hxa ↦ ?_⟩⟩
      exact ZFSet.notMem_empty x (hdisj ▸ ZFSet.mem_inter.mpr ⟨hxa, hx⟩)
    have hCar := hA'car T hTM hTsub
    rw [hTA', hTcA', zfLebesgueOuterMeasure_zfTranslate hM hA'sub htM] at hCar
    have hT_gt : ENNReal.ofReal ((3 / 2 : ℝ) * μ) < zfLebesgueOuterMeasure M T := by
      calc ENNReal.ofReal ((3 / 2 : ℝ) * μ)
          = ENNReal.ofReal ((3 / 4 : ℝ) * μ + (3 / 4 : ℝ) * μ) := by ring_nf
        _ = ENNReal.ofReal ((3 / 4 : ℝ) * μ) + ENNReal.ofReal ((3 / 4 : ℝ) * μ) :=
            ENNReal.ofReal_add (by linarith) (by linarith)
        _ < zfLebesgueOuterMeasure M A' + zfLebesgueOuterMeasure M A' :=
            ENNReal.add_lt_add hA'_gt hA'_gt
        _ = zfLebesgueOuterMeasure M T := hCar.symm
    obtain ⟨g, hg, hglen, hcov1, hcov2⟩ := mergeSeq_exists hM hfcov'.2.1 K htM
    have hgCov : IsZFIntervalCover M T g := isZFIntervalCover_iff.mpr <| by
      refine ⟨hTsub, hg, fun u hu ↦ ?_⟩
      rcases ZFSet.mem_union.mp hu with huA' | huB
      · have huV := (ZFSet.mem_inter.mp huA').2
        exact hcov1 u (hTsub hu) (mem_zfIntervalUnionFin_iff.mp huV).2
      · obtain ⟨_, v, hvA', hvEq⟩ := (mem_zfTranslate_iff hA'sub).mp huB
        have hvV := (ZFSet.mem_inter.mp hvA').2
        obtain ⟨n, hn, h1, h2⟩ := (mem_zfIntervalUnionFin_iff.mp hvV).2
        exact hcov2 u (hTsub hu) ⟨n, hn, by linarith, by linarith⟩
    have hrange_le : (∑ n ∈ Finset.range K, zfIntervalTermLen M f n) ≤ zfIntervalSeqLength M f := by
      rw [zfIntervalSeqLength_def]
      exact sum_le_tsum (Finset.range K)
    have hKt_lt : (K : ℝ≥0∞) * ENNReal.ofReal |t| < ENNReal.ofReal (μ / 4) := by
      calc (K : ℝ≥0∞) * ENNReal.ofReal |t|
          ≤ (K : ℝ≥0∞) * ENNReal.ofReal rad := by gcongr
        _ = ENNReal.ofReal ((K : ℝ) * rad) := by
            rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
        _ < ENNReal.ofReal (μ / 4) := by
            refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
            have hKlt : (K : ℝ) < (K : ℝ) + 1 := by linarith
            calc (K : ℝ) * (μ / (4 * ((K : ℝ) + 1)))
                < ((K : ℝ) + 1) * (μ / (4 * ((K : ℝ) + 1))) := by gcongr
              _ = μ / 4 := by field_simp
    have hT_lt : zfLebesgueOuterMeasure M T < ENNReal.ofReal ((3 / 2 : ℝ) * μ) := by
      calc zfLebesgueOuterMeasure M T
          ≤ zfIntervalSeqLength M g := by rw [zfLebesgueOuterMeasure_def]; exact iInf₂_le g hgCov
        _ ≤ (∑ n ∈ Finset.range K, zfIntervalTermLen M f n) +
              (K : ℝ≥0∞) * ENNReal.ofReal |t| := hglen
        _ < ENNReal.ofReal ((5 / 4 : ℝ) * μ) + ENNReal.ofReal (μ / 4) :=
            ENNReal.add_lt_add (hrange_le.trans_lt hflen) hKt_lt
        _ = ENNReal.ofReal ((3 / 2 : ℝ) * μ) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    exact not_lt_of_ge hT_gt.le hT_lt
  obtain ⟨v, hv⟩ := hAB_disj_contra
  obtain ⟨hvA', hvB⟩ := ZFSet.mem_inter.mp hv
  obtain ⟨_, u, huA', huEq⟩ := (mem_zfTranslate_iff hA'sub).mp hvB
  have huS : u ∈ S := (ZFSet.mem_inter.mp (ZFSet.mem_inter.mp huA').1).1
  have hvS : v ∈ S := (ZFSet.mem_inter.mp (ZFSet.mem_inter.mp hvA').1).1
  exact ⟨u, huS, v, hvS, q, by linarith⟩

/-- Bounded / finite-outer-measure form of the internal Herrlich–Rhineghost theorem in `M`:
if `S` is Carathéodory measurable with `0 < zfLebesgueOuterMeasure M S < ⊤`, then `S` contains
`u, v` with `zfToReal M v - zfToReal M u ∈ ℚ + √2` (without requiring `AC_ω` in `M`). -/
theorem exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueOuterMeasure_pos_of_lt_top {M : ZFClass.{u}}
    (hM : M.IsZFModel) {S : ZFSet.{u}} (hSm : IsZFLebesgueMeasurable M S)
    (hpos : 0 < zfLebesgueOuterMeasure M S) (hlt : zfLebesgueOuterMeasure M S < ⊤) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ q : ℚ, zfToReal M v - zfToReal M u = (q : ℝ) + Real.sqrt 2 := by
  refine exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueMeasure_pos hM hSm ?_
  let μ : ℝ := (zfLebesgueOuterMeasure M S).toReal
  have hμpos : 0 < μ := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hμeq : zfLebesgueOuterMeasure M S = ENNReal.ofReal μ := (ENNReal.ofReal_toReal hlt.ne).symm
  have hlt_cover : (⨅ f, ⨅ (_ : IsZFIntervalCover M S f), zfIntervalSeqLength M f) <
      ENNReal.ofReal ((5 / 4 : ℝ) * μ) := by
    rw [← zfLebesgueOuterMeasure_def, hμeq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  simp only [iInf_lt_iff] at hlt_cover
  obtain ⟨f, hfcov, hflen⟩ := hlt_cover
  have hfcov' := isZFIntervalCover_iff.mp hfcov
  have hSm' := isZFLebesgueMeasurable_iff.mp hSm
  have hsum_ne_top : zfIntervalSeqLength M f ≠ ⊤ := (hflen.trans ENNReal.ofReal_lt_top).ne
  have htail_tendsto := ENNReal.tendsto_sum_nat_add (fun n ↦ zfIntervalTermLen M f n)
    (by simpa [zfIntervalSeqLength_def] using hsum_ne_top)
  rw [ENNReal.tendsto_atTop_zero] at htail_tendsto
  obtain ⟨K, hK⟩ := htail_tendsto (ENNReal.ofReal (μ / 4))
    (ENNReal.ofReal_pos.mpr (by linarith))
  have hKlen : (∑' n : ℕ, zfIntervalTermLen M f (n + K)) < ENNReal.ofReal (μ / 2) :=
    (hK K le_rfl).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  let V := zfIntervalUnionFin M f K
  obtain ⟨fTail, hfTail, hfTailEnd, hfTailLen⟩ := zfTailSeq_exists hM hfcov'.2.1 K
  have hfTailCov : IsZFIntervalCover M (S \ V) fTail := isZFIntervalCover_iff.mpr <| by
    refine ⟨fun _ h ↦ hSm'.2.1 (ZFSet.mem_sdiff.mp h).1, hfTail, fun u hu ↦ ?_⟩
    obtain ⟨huS, huV⟩ := ZFSet.mem_sdiff.mp hu
    obtain ⟨n, haₙ, hbₙ⟩ := hfcov'.2.2 u huS
    have hge : K ≤ n := by
      by_contra! hn
      exact huV (mem_zfIntervalUnionFin_iff.mpr ⟨hSm'.2.1 huS, n, hn, haₙ, hbₙ⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact ⟨m, by rw [hfTailEnd m]; exact ⟨haₙ, hbₙ⟩⟩
  have hSV_lt : zfLebesgueOuterMeasure M (S \ V) < ENNReal.ofReal (μ / 2) := by
    rw [zfLebesgueOuterMeasure_def]
    exact (iInf₂_le fTail hfTailCov).trans_lt (hfTailLen.symm ▸ hKlen)
  have hV_pos : 0 < zfLebesgueOuterMeasure M (S ∩ V) := by
    by_contra! h0
    have h0' : zfLebesgueOuterMeasure M (S ∩ V) = 0 := le_antisymm h0 (zero_le)
    have hEq : S = (S ∩ V) ∪ (S \ V) := by
      ext x; simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]; tauto
    have hle : zfLebesgueOuterMeasure M S ≤
        zfLebesgueOuterMeasure M (S ∩ V) + zfLebesgueOuterMeasure M (S \ V) := by
      calc zfLebesgueOuterMeasure M S
          = zfLebesgueOuterMeasure M ((S ∩ V) ∪ (S \ V)) := by rw [← hEq]
        _ ≤ zfLebesgueOuterMeasure M (S ∩ V) + zfLebesgueOuterMeasure M (S \ V) :=
            zfLebesgueOuterMeasure_union_le hM _ _
    rw [h0', zero_add, hμeq] at hle
    have := hle.trans_lt hSV_lt
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)] at this
    linarith
  have hbd_all : ∀ k : ℕ, ∃ N : ℕ, ∀ n < k,
      -(N : ℝ) ≤ (zfIntervalEndpoints M f n).1 ∧ (zfIntervalEndpoints M f n).2 ≤ (N : ℝ) := by
    intro k; induction k with
    | zero => exact ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt
        (max |(zfIntervalEndpoints M f k).1| |(zfIntervalEndpoints M f k).2|)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt' | rfl
      · obtain ⟨hl, hr⟩ := hN₁ n hlt'
        have hle : (N₁ : ℝ) ≤ max N₁ N₂ := Nat.cast_le.mpr (le_max_left _ _)
        exact ⟨by linarith, hr.trans hle⟩
      · have hle : (N₂ : ℝ) ≤ max N₁ N₂ := Nat.cast_le.mpr (le_max_right _ _)
        have h1 := abs_le.mp ((le_max_left _ _).trans hN₂.le)
        have h2 := abs_le.mp ((le_max_right _ _).trans hN₂.le)
        exact ⟨by linarith, h2.2.trans hle⟩
  obtain ⟨N, hN⟩ := hbd_all K
  have hsub : S ∩ V ⊆ S ∩ zfOpenInterval M (-(N : ℝ)) (N : ℝ) := fun u hu ↦ by
    obtain ⟨huS, huV⟩ := ZFSet.mem_inter.mp hu
    obtain ⟨huR, n, hn, h1, h2⟩ := mem_zfIntervalUnionFin_iff.mp huV
    obtain ⟨hl, hr⟩ := hN n hn
    exact ZFSet.mem_inter.mpr
      ⟨huS, mem_zfOpenInterval_iff.mpr ⟨huR, hl.trans_lt h1, h2.trans_le hr⟩⟩
  rw [zfLebesgueMeasure_def]
  exact hV_pos.trans_le ((zfLebesgueOuterMeasure_mono hsub).trans (le_iSup (fun m : ℕ ↦
    zfLebesgueOuterMeasure M (S ∩ zfOpenInterval M (-(m : ℝ)) (m : ℝ))) N))

/-! ### 3. Agreement with Ambient `MeasureTheory.volume` when `M = Set.univ` -/

private lemma isOpen_eq_disjoint_iUnion_Ioo {U : Set ℝ} (hU : IsOpen U)
    (hUfin : MeasureTheory.volume U < ⊤) :
    ∃ a b : ℕ → ℝ, U = ⋃ n : ℕ, Set.Ioo (a n) (b n) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ Set.Ioo (a n) (b n)) := by
  let SL (q : ℚ) : Set ℝ := {y : ℝ | y ≤ (q : ℝ) ∧ Set.Icc y (q : ℝ) ⊆ U}
  let SR (q : ℚ) : Set ℝ := {y : ℝ | (q : ℝ) ≤ y ∧ Set.Icc (q : ℝ) y ⊆ U}
  have hSL_bdd : ∀ q : ℚ, BddBelow (SL q) := fun q ↦ by
    by_contra hnot
    rw [not_bddBelow_iff] at hnot
    have hsub : Set.Iic (q : ℝ) ⊆ U := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hnot x
      exact hy.2 ⟨hyx.le, hx⟩
    have hinf : MeasureTheory.volume U = ⊤ :=
      top_unique (Real.volume_Iic ▸ MeasureTheory.measure_mono hsub)
    exact hUfin.ne hinf
  have hSR_bdd : ∀ q : ℚ, BddAbove (SR q) := fun q ↦ by
    by_contra hnot
    rw [not_bddAbove_iff] at hnot
    have hsub : Set.Ici (q : ℝ) ⊆ U := fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hnot x
      exact hy.2 ⟨hx, hxy.le⟩
    have hinf : MeasureTheory.volume U = ⊤ :=
      top_unique (Real.volume_Ici ▸ MeasureTheory.measure_mono hsub)
    exact hUfin.ne hinf
  let aQ (q : ℚ) : ℝ := sInf (SL q)
  let bQ (q : ℚ) : ℝ := sSup (SR q)
  have hmem_Ioo : ∀ {q : ℚ}, (q : ℝ) ∈ U → (q : ℝ) ∈ Set.Ioo (aQ q) (bQ q) := fun {q} hq ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ hq
    have hsubL : Set.Icc ((q : ℝ) - r / 2) (q : ℝ) ⊆ U := fun x hx ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hsubR : Set.Icc (q : ℝ) ((q : ℝ) + r / 2) ⊆ U := fun x hx ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ⟨(csInf_le (hSL_bdd q) ⟨by linarith, hsubL⟩).trans_lt (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup (hSR_bdd q) ⟨by linarith, hsubR⟩)⟩
  have hIoo_sub : ∀ {q : ℚ}, (q : ℝ) ∈ U → Set.Ioo (aQ q) (bQ q) ⊆ U := fun {q} hq x hx ↦ by
    rcases le_total x (q : ℝ) with hxq | hqx
    · obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt
        (show (SL q).Nonempty from ⟨(q : ℝ), ⟨le_rfl, by simpa using hq⟩⟩) hx.1
      exact hy.2 ⟨hyx.le, hxq⟩
    · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup
        (show (SR q).Nonempty from ⟨(q : ℝ), ⟨le_rfl, by simpa using hq⟩⟩) hx.2
      exact hy.2 ⟨hqx, hxy.le⟩
  have hdisj_or_eq : ∀ {q₁ q₂ : ℚ}, (q₁ : ℝ) ∈ U → (q₂ : ℝ) ∈ U →
      Disjoint (Set.Ioo (aQ q₁) (bQ q₁)) (Set.Ioo (aQ q₂) (bQ q₂)) ∨
        (aQ q₁ = aQ q₂ ∧ bQ q₁ = bQ q₂) := fun {q₁ q₂} hq₁ hq₂ ↦ by
    by_cases hdisj : Disjoint (Set.Ioo (aQ q₁) (bQ q₁)) (Set.Ioo (aQ q₂) (bQ q₂))
    · exact Or.inl hdisj
    · refine Or.inr ?_
      obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.mp hdisj
      have hmid : Set.Icc (min (q₁ : ℝ) (q₂ : ℝ)) (max (q₁ : ℝ) (q₂ : ℝ)) ⊆ U := by
        have h1 := hIoo_sub hq₁
        have h2 := hIoo_sub hq₂
        have hz1' := hmem_Ioo hq₁
        have hz2' := hmem_Ioo hq₂
        intro x hx
        rcases le_total x z with hxz | hzx
        · have hxa : min (q₁ : ℝ) (q₂ : ℝ) ≤ x := hx.1
          rcases min_cases (q₁ : ℝ) (q₂ : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact h1 ⟨(hz1'.1.trans_le (hmin ▸ hxa)), hxz.trans_lt hz1.2⟩
          · exact h2 ⟨(hz2'.1.trans_le (hmin ▸ hxa)), hxz.trans_lt hz2.2⟩
        · have hxb : x ≤ max (q₁ : ℝ) (q₂ : ℝ) := hx.2
          rcases max_cases (q₁ : ℝ) (q₂ : ℝ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · exact h1 ⟨hz1.1.trans_le hzx, (hxb.trans_eq hmax).trans_lt hz1'.2⟩
          · exact h2 ⟨hz2.1.trans_le hzx, (hxb.trans_eq hmax).trans_lt hz2'.2⟩
      have hSL_sub : ∀ {p r : ℚ}, (p : ℝ) ∈ U → (r : ℝ) ∈ U →
          Set.Icc (min (p : ℝ) (r : ℝ)) (max (p : ℝ) (r : ℝ)) ⊆ U → aQ r ≤ aQ p :=
        fun {p r} hp hr hm ↦ by
          refine le_csInf
            (show (SL p).Nonempty from ⟨(p : ℝ), ⟨le_rfl, by simpa using hp⟩⟩) fun y hy ↦ ?_
          have hmem' : min y (r : ℝ) ∈ SL r := by
            refine ⟨min_le_right _ _, fun x hx ↦ ?_⟩
            rcases le_total y x with hyx | hxy
            · rcases le_total x (p : ℝ) with hxp | hpx
              · exact hy.2 ⟨hyx, hxp⟩
              · exact hm ⟨(min_le_left (p : ℝ) (r : ℝ)).trans hpx,
                  hx.2.trans (le_max_right _ _)⟩
            · have hyU : y ∈ U := hy.2 ⟨le_rfl, hy.1⟩
              rcases min_cases y (r : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · exact (le_antisymm (hmin ▸ hx.1) hxy) ▸ hyU
              · exact (le_antisymm hx.2 (hmin ▸ hx.1)) ▸ hr
          exact (csInf_le (hSL_bdd r) hmem').trans (min_le_left _ _)
      have hSR_sub : ∀ {p r : ℚ}, (p : ℝ) ∈ U → (r : ℝ) ∈ U →
          Set.Icc (min (p : ℝ) (r : ℝ)) (max (p : ℝ) (r : ℝ)) ⊆ U → bQ p ≤ bQ r :=
        fun {p r} hp hr hm ↦ by
          refine csSup_le
            (show (SR p).Nonempty from ⟨(p : ℝ), ⟨le_rfl, by simpa using hp⟩⟩) fun y hy ↦ ?_
          have hmem' : max y (r : ℝ) ∈ SR r := by
            refine ⟨le_max_right _ _, fun x hx ↦ ?_⟩
            rcases le_total x y with hxy | hyx
            · rcases le_total (p : ℝ) x with hpx | hxp
              · exact hy.2 ⟨hpx, hxy⟩
              · exact hm ⟨(min_le_right (p : ℝ) (r : ℝ)).trans hx.1,
                  hxp.trans (le_max_left _ _)⟩
            · have hyU : y ∈ U := hy.2 ⟨hy.1, le_rfl⟩
              rcases max_cases y (r : ℝ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
              · exact (le_antisymm hyx (hmax ▸ hx.2)) ▸ hyU
              · exact (le_antisymm (hmax ▸ hx.2) hx.1) ▸ hr
          exact (le_max_left _ _).trans (le_csSup (hSR_bdd r) hmem')
      have hm' : Set.Icc (min (q₂ : ℝ) (q₁ : ℝ)) (max (q₂ : ℝ) (q₁ : ℝ)) ⊆ U := by
        simpa [min_comm, max_comm] using hmid
      exact ⟨le_antisymm (hSL_sub hq₂ hq₁ hm') (hSL_sub hq₁ hq₂ hmid),
        le_antisymm (hSR_sub hq₁ hq₂ hmid) (hSR_sub hq₂ hq₁ hm')⟩
  let e : ℕ → ℚ := fun n ↦ (Encodable.decode (α := ℚ) n).getD 0
  have he : Function.Surjective e := fun q ↦ ⟨Encodable.encode q, by simp [e, Encodable.encodek]⟩
  let P (n : ℕ) : Prop := (e n : ℝ) ∈ U ∧ ∀ m < n, (e m : ℝ) ∈ U → (aQ (e m), bQ (e m)) ≠
    (aQ (e n), bQ (e n))
  classical
  let a : ℕ → ℝ := fun n ↦ if P n then aQ (e n) else 0
  let b : ℕ → ℝ := fun n ↦ if P n then bQ (e n) else 0
  refine ⟨a, b, ?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (show x - r / 2 < x + r / 2 by linarith)
      have hsubLU : Set.Icc (x - r / 2) (x + r / 2) ⊆ U := fun y hy ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2])
      have hqU : (q : ℝ) ∈ U := hsubLU ⟨hql.le, hqr.le⟩
      have hx_in : x ∈ Set.Ioo (aQ q) (bQ q) := by
        have hL : x - r / 2 ∈ SL q :=
          ⟨hql.le, fun y hy ↦ hsubLU ⟨hy.1, hy.2.trans hqr.le⟩⟩
        have hR : x + r / 2 ∈ SR q :=
          ⟨hqr.le, fun y hy ↦ hsubLU ⟨hql.le.trans hy.1, hy.2⟩⟩
        exact ⟨(csInf_le (hSL_bdd q) hL).trans_lt (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup (hSR_bdd q) hR)⟩
      have hex : ∃ n : ℕ, (e n : ℝ) ∈ U ∧ (aQ (e n), bQ (e n)) = (aQ q, bQ q) := by
        obtain ⟨n, rfl⟩ := he q; exact ⟨n, hqU, rfl⟩
      let n₀ := Nat.find hex
      have hn₀ : P n₀ := ⟨(Nat.find_spec hex).1, fun m hm hmU hEq ↦
        Nat.find_min hex hm ⟨hmU, hEq.trans (Nat.find_spec hex).2⟩⟩
      obtain ⟨hspec1, hspec2⟩ := Prod.mk.inj (Nat.find_spec hex).2
      refine ⟨n₀, ?_⟩
      change (if P n₀ then aQ (e n₀) else 0) < x ∧ x < (if P n₀ then bQ (e n₀) else 0)
      simp only [hn₀, ↓reduceIte]
      change aQ (e (Nat.find hex)) < x ∧ x < bQ (e (Nat.find hex))
      rw [hspec1, hspec2]
      exact hx_in
    · rintro ⟨n, haₙ, hbₙ⟩
      by_cases hPn : P n
      · simp only [a, b, hPn, ↓reduceIte] at haₙ hbₙ
        exact hIoo_sub hPn.1 ⟨haₙ, hbₙ⟩
      · simp only [a, b, hPn, ↓reduceIte] at haₙ hbₙ; linarith
  · have hlt_disj : ∀ {m n : ℕ}, m < n →
        Disjoint (Set.Ioo (a m) (b m)) (Set.Ioo (a n) (b n)) := fun {m n} hmn ↦ by
      by_cases hPm : P m <;> by_cases hPn : P n
      · simp only [a, b, hPm, hPn, ↓reduceIte]
        rcases hdisj_or_eq hPm.1 hPn.1 with hdisj | hEq
        · exact hdisj
        · exact absurd (Prod.ext hEq.1 hEq.2) (hPn.2 m hmn hPm.1)
      · have hempty : Set.Ioo (a n) (b n) = ∅ := by simp [a, b, hPn]
        simp [hempty]
      · have hempty : Set.Ioo (a m) (b m) = ∅ := by simp [a, b, hPm]
        simp [hempty]
      · have hempty : Set.Ioo (a m) (b m) = ∅ := by simp [a, b, hPm]
        simp [hempty]
    intro m n hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact hlt_disj hmn
    · exact (hlt_disj hnm).symm

theorem zfLebesgueOuterMeasure_univ {S_zf : ZFSet.{u}} (hsub : S_zf ⊆ realsZF Set.univ) :
    zfLebesgueOuterMeasure Set.univ S_zf =
      MeasureTheory.volume {x : ℝ | realToZFSet.{u} x ∈ S_zf} := by
  let S : Set ℝ := {x : ℝ | realToZFSet.{u} x ∈ S_zf}
  refine le_antisymm ?_ ?_
  · by_cases htop : MeasureTheory.volume S = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨U, hSU, hUopen, hUvol⟩ := Set.exists_isOpen_lt_of_lt S
      (MeasureTheory.volume S + ε) (ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hε).ne')
    have hUfin : MeasureTheory.volume U < ⊤ :=
      hUvol.trans (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr htop, ENNReal.coe_lt_top⟩)
    obtain ⟨a, b, hUeq, hUdisj⟩ := isOpen_eq_disjoint_iUnion_Ioo hUopen hUfin
    let f : ZFSet.{u} := (ZFSet.omega.prod ((realsZF Set.univ).prod (realsZF Set.univ))).sep
      fun np ↦ ∃ n : ℕ, np = ZFSet.pair (natZF n)
        (ZFSet.pair (realToZFSet (a n)) (realToZFSet (b n)))
    have hf : IsZFIntervalSeq Set.univ f := isZFIntervalSeq_iff.mpr <| by
      refine ⟨Set.mem_univ _, fun x hx ↦ ?_, fun k hk ↦ ?_⟩
      · exact (ZFSet.mem_sep.mp hx).1
      · obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hk
        have haR : realToZFSet.{u} (a n) ∈ realsZF Set.univ :=
          realToZFSet_mem_realsZF_iff.mpr (Set.mem_univ _)
        have hbR : realToZFSet.{u} (b n) ∈ realsZF Set.univ :=
          realToZFSet_mem_realsZF_iff.mpr (Set.mem_univ _)
        refine ⟨ZFSet.pair (realToZFSet (a n)) (realToZFSet (b n)),
          ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
            ⟨hk, ZFSet.pair_mem_prod.mpr ⟨haR, hbR⟩⟩, n, rfl⟩, fun y hy ↦ ?_⟩
        obtain ⟨_, m, hEq⟩ := ZFSet.mem_sep.mp hy
        obtain ⟨hm, rfl⟩ := ZFSet.pair_injective hEq
        rw [natZF_injective hm]
    have hend : ∀ n : ℕ, zfIntervalEndpoints Set.univ f n = (a n, b n) := fun n ↦ by
      have haR : realToZFSet.{u} (a n) ∈ realsZF Set.univ :=
        realToZFSet_mem_realsZF_iff.mpr (Set.mem_univ _)
      have hbR : realToZFSet.{u} (b n) ∈ realsZF Set.univ :=
        realToZFSet_mem_realsZF_iff.mpr (Set.mem_univ _)
      have hmem : ZFSet.pair (natZF n)
          (ZFSet.pair (realToZFSet (a n)) (realToZFSet (b n))) ∈ f :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩, ZFSet.pair_mem_prod.mpr ⟨haR, hbR⟩⟩, n, rfl⟩
      rw [zfIntervalEndpoints_eq hf haR hbR hmem,
        zfToReal_realToZFSet (Set.mem_univ _), zfToReal_realToZFSet (Set.mem_univ _)]
    have hcov : IsZFIntervalCover Set.univ S_zf f := isZFIntervalCover_iff.mpr <| by
      refine ⟨hsub, hf, fun u hu ↦ ?_⟩
      have hxU : zfToReal Set.univ u ∈ U := hSU <| by
        change realToZFSet (zfToReal Set.univ u) ∈ S_zf
        rwa [realToZFSet_zfToReal (hsub hu)]
      rw [hUeq] at hxU
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxU
      exact ⟨n, by rw [hend n]; exact hn⟩
    have hlen : zfIntervalSeqLength Set.univ f = MeasureTheory.volume U := by
      rw [zfIntervalSeqLength_def, hUeq,
        MeasureTheory.measure_iUnion hUdisj (fun _ ↦ measurableSet_Ioo)]
      refine tsum_congr fun n ↦ ?_
      rw [zfIntervalTermLen_def, hend n, Real.volume_Ioo]
    rw [zfLebesgueOuterMeasure_def]
    exact ((iInf₂_le f hcov).trans_eq hlen).trans hUvol.le
  · rw [zfLebesgueOuterMeasure_def]
    refine le_iInf₂ fun f hfcov ↦ ?_
    have hSU : S ⊆ ⋃ n : ℕ,
        Set.Ioo (zfIntervalEndpoints Set.univ f n).1 (zfIntervalEndpoints Set.univ f n).2 := by
      intro x hx
      obtain ⟨n, h1, h2⟩ := (isZFIntervalCover_iff.mp hfcov).2.2 (realToZFSet x) hx
      rw [zfToReal_realToZFSet (Set.mem_univ _)] at h1 h2
      exact Set.mem_iUnion.mpr ⟨n, h1, h2⟩
    calc MeasureTheory.volume S
        ≤ MeasureTheory.volume (⋃ n : ℕ,
            Set.Ioo (zfIntervalEndpoints Set.univ f n).1 (zfIntervalEndpoints Set.univ f n).2) :=
          MeasureTheory.measure_mono hSU
      _ ≤ ∑' n : ℕ, MeasureTheory.volume
            (Set.Ioo (zfIntervalEndpoints Set.univ f n).1 (zfIntervalEndpoints Set.univ f n).2) :=
          MeasureTheory.measure_iUnion_le _
      _ = zfIntervalSeqLength Set.univ f := by
          rw [zfIntervalSeqLength_def]
          refine tsum_congr fun n ↦ ?_
          rw [zfIntervalTermLen_def, Real.volume_Ioo]

theorem zfLebesgueMeasure_univ {S_zf : ZFSet.{u}} (hsub : S_zf ⊆ realsZF Set.univ) :
    zfLebesgueMeasure Set.univ S_zf =
      MeasureTheory.volume {x : ℝ | realToZFSet.{u} x ∈ S_zf} := by
  let S : Set ℝ := {x : ℝ | realToZFSet.{u} x ∈ S_zf}
  have hterm : ∀ N : ℕ, zfLebesgueOuterMeasure Set.univ
      (S_zf ∩ zfOpenInterval Set.univ (-(N : ℝ)) (N : ℝ)) =
      MeasureTheory.volume (S ∩ Set.Ioo (-(N : ℝ)) (N : ℝ)) := fun N ↦ by
    have hsubN : S_zf ∩ zfOpenInterval Set.univ (-(N : ℝ)) (N : ℝ) ⊆ realsZF Set.univ :=
      fun _ h ↦ hsub (ZFSet.mem_inter.mp h).1
    rw [zfLebesgueOuterMeasure_univ hsubN]
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, ZFSet.mem_inter, mem_zfOpenInterval_iff, Set.mem_inter_iff,
      Set.mem_Ioo, S]
    rw [zfToReal_realToZFSet (Set.mem_univ _)]
    exact ⟨fun ⟨hx, _, h⟩ ↦ ⟨hx, h⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, realToZFSet_mem_realsZF_iff.mpr (Set.mem_univ _), h⟩⟩
  simp_rw [zfLebesgueMeasure_def, hterm]
  have hmono : Monotone fun N : ℕ ↦ S ∩ Set.Ioo (-(N : ℝ)) (N : ℝ) := fun m n hmn ↦
    Set.inter_subset_inter_right S (Set.Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.mpr hmn))
      (Nat.cast_le.mpr hmn))
  have hUnion : (⋃ N : ℕ, S ∩ Set.Ioo (-(N : ℝ)) (N : ℝ)) = S := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    have hax := abs_lt.mp hN
    exact ⟨N, hx, hax.1, hax.2⟩
  rw [← hmono.measure_iUnion, hUnion]

theorem isZFLebesgueMeasurable_univ_iff {S_zf : ZFSet.{u}} (hsub : S_zf ⊆ realsZF Set.univ) :
    IsZFLebesgueMeasurable Set.univ S_zf ↔
      MeasureTheory.NullMeasurableSet {x : ℝ | realToZFSet.{u} x ∈ S_zf} MeasureTheory.volume := by
  let S : Set ℝ := {x : ℝ | realToZFSet.{u} x ∈ S_zf}
  constructor
  · intro hm
    obtain ⟨_, _, hcar⟩ := isZFLebesgueMeasurable_iff.mp hm
    have hpart : ∀ N : ℕ,
        MeasureTheory.NullMeasurableSet (S ∩ Set.Ioo (-(N : ℝ)) (N : ℝ)) MeasureTheory.volume :=
      fun N ↦ by
      let IN : Set ℝ := Set.Ioo (-(N : ℝ)) (N : ℝ)
      let M_N : Set ℝ := MeasureTheory.toMeasurable MeasureTheory.volume (S ∩ IN) ∩ IN
      have hMNm : MeasurableSet M_N :=
        (MeasureTheory.measurableSet_toMeasurable _ _).inter measurableSet_Ioo
      have hsubM : S ∩ IN ⊆ M_N := fun x hx ↦
        ⟨MeasureTheory.subset_toMeasurable _ _ hx, hx.2⟩
      have hMN_S : M_N ∩ S = S ∩ IN := by
        ext x; constructor
        · rintro ⟨⟨_, hx2⟩, hxS⟩; exact ⟨hxS, hx2⟩
        · intro hx; exact ⟨hsubM hx, hx.1⟩
      have hvol_MN : MeasureTheory.volume M_N ≤ MeasureTheory.volume (S ∩ IN) := by
        calc MeasureTheory.volume M_N
            ≤ MeasureTheory.volume (MeasureTheory.toMeasurable MeasureTheory.volume (S ∩ IN)) :=
              MeasureTheory.measure_mono Set.inter_subset_left
          _ = MeasureTheory.volume (S ∩ IN) := MeasureTheory.measure_toMeasurable _
      have hvol_fin : MeasureTheory.volume M_N < ⊤ := by
        calc MeasureTheory.volume M_N
            ≤ MeasureTheory.volume (S ∩ IN) := hvol_MN
          _ ≤ MeasureTheory.volume IN := MeasureTheory.measure_mono Set.inter_subset_right
          _ = ENNReal.ofReal ((N : ℝ) - (-(N : ℝ))) := Real.volume_Ioo
          _ < ⊤ := ENNReal.ofReal_lt_top
      let T_zf : ZFSet.{u} := (realsZF Set.univ).sep fun u ↦ zfToReal Set.univ u ∈ M_N
      have hTsub : T_zf ⊆ realsZF Set.univ := fun _ h ↦ (ZFSet.mem_sep.mp h).1
      have hT_eq : {x : ℝ | realToZFSet.{u} x ∈ T_zf} = M_N := by
        ext x; simp only [Set.mem_ofPred_eq, T_zf, ZFSet.mem_sep]
        rw [zfToReal_realToZFSet (Set.mem_univ _)]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨realToZFSet_mem_realsZF_iff.mpr (Set.mem_univ _), h⟩⟩
      have hTS_eq : {x : ℝ | realToZFSet.{u} x ∈ T_zf ∩ S_zf} = M_N ∩ S := by
        ext x; simp [← hT_eq, S]
      have hTcS_eq : {x : ℝ | realToZFSet.{u} x ∈ T_zf \ S_zf} = M_N \ S := by
        ext x; simp [← hT_eq, S]
      have hC := hcar T_zf (Set.mem_univ _) hTsub
      rw [zfLebesgueOuterMeasure_univ hTsub,
        zfLebesgueOuterMeasure_univ (fun _ h ↦ hTsub (ZFSet.mem_inter.mp h).1),
        zfLebesgueOuterMeasure_univ (fun _ h ↦ hTsub (ZFSet.mem_sdiff.mp h).1),
        hT_eq, hTS_eq, hTcS_eq, hMN_S] at hC
      have hge : MeasureTheory.volume M_N ≤ MeasureTheory.volume (S ∩ IN) := hvol_MN
      have hle : MeasureTheory.volume (S ∩ IN) ≤ MeasureTheory.volume M_N :=
        MeasureTheory.measure_mono hsubM
      have heq_MN : MeasureTheory.volume M_N = MeasureTheory.volume (S ∩ IN) := le_antisymm hge hle
      have hsdiff0 : MeasureTheory.volume (M_N \ S) = 0 := by
        by_contra h0
        have hlt := ENNReal.lt_add_right (heq_MN ▸ hvol_fin.ne) h0
        rw [← hC, heq_MN] at hlt
        exact lt_irrefl _ hlt
      have hae : (S ∩ IN : Set ℝ) =ᵐ[MeasureTheory.volume] M_N := by
        rw [MeasureTheory.ae_eq_set]
        exact ⟨MeasureTheory.measure_mono_null (Set.sdiff_eq_empty.mpr hsubM).subset (by simp),
          by rwa [show M_N \ (S ∩ IN) = M_N \ S by
            ext x; refine ⟨fun ⟨hxM, hxS⟩ ↦ ⟨hxM, fun h ↦ hxS ⟨h, hxM.2⟩⟩,
              fun ⟨hxM, hxS⟩ ↦ ⟨hxM, fun h ↦ hxS h.1⟩⟩]⟩
      exact hMNm.nullMeasurableSet.congr hae.symm
    have hUnion : (⋃ N : ℕ, S ∩ Set.Ioo (-(N : ℝ)) (N : ℝ)) = S := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo]
      refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      have hax := abs_lt.mp hN
      exact ⟨N, hx, hax.1, hax.2⟩
    change MeasureTheory.NullMeasurableSet S MeasureTheory.volume
    rw [← hUnion]
    exact MeasureTheory.NullMeasurableSet.iUnion hpart
  · intro hm
    refine isZFLebesgueMeasurable_iff.mpr ⟨Set.mem_univ _, hsub, fun T _ hTsub ↦ ?_⟩
    rw [zfLebesgueOuterMeasure_univ hTsub,
      zfLebesgueOuterMeasure_univ (fun _ h ↦ hTsub (ZFSet.mem_inter.mp h).1),
      zfLebesgueOuterMeasure_univ (fun _ h ↦ hTsub (ZFSet.mem_sdiff.mp h).1)]
    have h1 : {x : ℝ | realToZFSet.{u} x ∈ T ∩ S_zf} =
        {x : ℝ | realToZFSet.{u} x ∈ T} ∩ S := by ext x; simp [S]
    have h2 : {x : ℝ | realToZFSet.{u} x ∈ T \ S_zf} =
        {x : ℝ | realToZFSet.{u} x ∈ T} \ S := by ext x; simp [S]
    rw [h1, h2]
    exact (MeasureTheory.measure_inter_add_sdiff₀ _ hm).symm

end Papers.arxiv_2309_06116
