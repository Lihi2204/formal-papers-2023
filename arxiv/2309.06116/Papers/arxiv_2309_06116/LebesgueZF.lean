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
public import Papers.arxiv_2309_06116.ShelahSoifer
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Internalized Lebesgue Measure and Herrlich–Rhineghost Theorem in $\mathsf{ZF}$ Models

Formalizes choice-free Lebesgue outer measure, Carathéodory measurability, $\sigma$-finite
Lebesgue measure (`zfLebesgueMeasure`), exact measure of intervals via internal Heine–Borel,
and the Herrlich–Rhineghost positive-measure difference property inside an arbitrary transitive
$\mathsf{ZF}$ model `M : ZFClass.{u}` (`M.IsZFModel`), together with exact agreement with
`MeasureTheory.volume` when `M = Set.univ`.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

open scoped ENNReal

variable {M : ZFClass.{u}}

/-! ### 0. Private Definability Helpers -/

private lemma lzfVecCons_succ {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs := funext fun i ↦ Matrix.cons_val_succ a xs i

private def IsLZFDT (M : ZFClass.{u}) (k : ℕ) (t : (Fin k → M) → ZFSet.{u}) : Prop :=
  (∀ xs, t xs ∈ M) ∧ ZFClass.IsDef M (k + 1) (fun xs ↦ (xs 0).1 = t (xs ∘ Fin.succ))

private lemma lzfVar {M : ZFClass.{u}} {k : ℕ} (i : Fin k) :
    IsLZFDT M k (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, ZFClass.IsDef.of_eq 0 i.succ⟩

private lemma lzfConst {M : ZFClass.{u}} {k : ℕ} {c : ZFSet.{u}} (hc : c ∈ M) :
    IsLZFDT M k (fun _ ↦ c) := ⟨fun _ ↦ hc, ZFClass.IsDef.of_const_eq 0 ⟨c, hc⟩⟩

private lemma IsLZFDT.lift {M : ZFClass.{u}} {k : ℕ} {t : (Fin k → M) → ZFSet.{u}}
    (ht : IsLZFDT M k t) : IsLZFDT M (k + 1) (fun xs ↦ t (xs ∘ Fin.succ)) :=
  ⟨fun xs ↦ ht.1 (xs ∘ Fin.succ),
    (ht.2.relabel (Fin.cases 0 (fun j ↦ j.succ.succ))).congr fun xs ↦ by
      rw [show (xs ∘ Fin.cases 0 (fun j : Fin k ↦ j.succ.succ)) ∘ Fin.succ =
        (xs ∘ Fin.succ) ∘ Fin.succ from funext fun _ ↦ rfl]; rfl⟩

private lemma IsLZFDT.eq {M : ZFClass.{u}} {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsLZFDT M k t₁) (ht₂ : IsLZFDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs = t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and ht₂.2)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, lzfVecCons_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsLZFDT.mem {M : ZFClass.{u}} {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsLZFDT M k t₁) (ht₂ : IsLZFDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lzfVecCons_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsLZFDT.sub {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsLZFDT M k t₁) (ht₂ : IsLZFDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs ⊆ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex (ht₂.lift.2.and
    ((ZFClass.zfDef_sub.toIsDef hM).relabel ![1, 0]))))).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, lzfVecCons_succ]
    exact ⟨fun h ↦ ⟨⟨_, ht₁.1 xs⟩, rfl, ⟨_, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hs⟩ ↦ h1 ▸ h2 ▸ hs⟩

private lemma IsLZFDT.pair {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsLZFDT M k t₁) (ht₂ : IsLZFDT M k t₂) :
    IsLZFDT M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        lzfVecCons_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsLZFDT.succ {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsLZFDT M k t) :
    IsLZFDT M k (fun xs ↦ insert (t xs) (t xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.succ_mem (ht.1 xs),
    (ZFClass.IsDef.ex (ht.lift.2.and
      ((ZFClass.zfDef_isInsert.toIsDef hM).relabel ![0, 0, 1]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, lzfVecCons_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht.1 (xs ∘ Fin.succ)⟩, rfl, h⟩, fun ⟨_, h1, hi⟩ ↦ h1 ▸ hi⟩⟩

private lemma IsLZFDT.bex {M : ZFClass.{u}} (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsLZFDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((lzfVar 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, lzfVecCons_succ]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma IsLZFDT.ball {M : ZFClass.{u}} (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsLZFDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((lzfVar 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, lzfVecCons_succ]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma lzfSep_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

/-! ### 1. Decoding Relativized Dedekind Reals and Order Characterization -/

/-- Underlying real number represented by `u ∈ realsZF M`, defaulting to `0` outside
`realsZF M`. -/
noncomputable def zfToReal (M : ZFClass.{u}) (u : ZFSet.{u}) : ℝ :=
  @dite _ (u ∈ realsZF M) (Classical.propDecidable _)
    (fun hu ↦ (realsZFEquiv M ⟨u, hu⟩).1) (fun _ ↦ 0)

@[simp] theorem zfToReal_eq_realsZFEquiv {M : ZFClass.{u}} {u : ZFSet.{u}} (hu : u ∈ realsZF M) :
    zfToReal M u = (realsZFEquiv M ⟨u, hu⟩).1 :=
  dite_eq_left hu

theorem zfToReal_realToZFSet {M : ZFClass.{u}} {x : ℝ} (hx : realToZFSet.{u} x ∈ M) :
    zfToReal M (realToZFSet x) = x := by
  have hxR : realToZFSet.{u} x ∈ realsZF M := realToZFSet_mem_realsZF_iff.mpr hx
  rw [zfToReal, dite_eq_left hxR]
  exact realToZFSet_injective (realToZFSet_realsZFEquiv M ⟨realToZFSet x, hxR⟩)

theorem realToZFSet_zfToReal {M : ZFClass.{u}} {u : ZFSet.{u}} (hu : u ∈ realsZF M) :
    realToZFSet.{u} (zfToReal M u) = u := by
  rw [zfToReal, dite_eq_left hu]
  exact realToZFSet_realsZFEquiv M ⟨u, hu⟩

theorem zfToReal_mem_M {M : ZFClass.{u}} {u : ZFSet.{u}} (hu : u ∈ realsZF M) :
    realToZFSet.{u} (zfToReal M u) ∈ M := by
  rw [realToZFSet_zfToReal hu]; exact (mem_realsZF_iff.mp hu).1

theorem zfToReal_lt_iff {M : ZFClass.{u}} {u v : ZFSet.{u}}
    (hu : u ∈ realsZF M) (hv : v ∈ realsZF M) :
    zfToReal M u < zfToReal M v ↔ ∃ w ∈ v, w ∉ u := by
  have huEq : realToZFSet.{u} (zfToReal M u) = u := realToZFSet_zfToReal hu
  have hvEq : realToZFSet.{u} (zfToReal M v) = v := realToZFSet_zfToReal hv
  refine ⟨fun hlt ↦ ?_, fun ⟨w, hwv, hwu⟩ ↦ ?_⟩
  · obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn hlt
    refine ⟨encodeRat q, ?_, fun hm ↦ ?_⟩
    · rw [← hvEq, mem_realToZFSet_iff, decodeFrac_encodeRat]
      exact ⟨encodeRat_mem_fracCodeSet q, hqv⟩
    · rw [← huEq, mem_realToZFSet_iff, decodeFrac_encodeRat] at hm
      exact not_lt_of_gt hqu hm.2
  · rw [← hvEq, mem_realToZFSet_iff] at hwv
    by_contra! hle
    exact hwu (huEq ▸ mem_realToZFSet_iff.mpr ⟨hwv.1, hwv.2.trans_le hle⟩)

theorem zfToReal_le_iff {M : ZFClass.{u}} {u v : ZFSet.{u}}
    (hu : u ∈ realsZF M) (hv : v ∈ realsZF M) :
    zfToReal M u ≤ zfToReal M v ↔ u ⊆ v := by
  rw [← not_lt, zfToReal_lt_iff hv hu]; push Not; exact Iff.rfl

theorem zfToReal_injOn {M : ZFClass.{u}} :
    Set.InjOn (zfToReal M) {u | u ∈ realsZF M} := by
  intro u hu v hv hEq
  rw [← realToZFSet_zfToReal hu, ← realToZFSet_zfToReal hv, hEq]

lemma zfToReal_le_decodeFrac_iff {M : ZFClass.{u}} {u w : ZFSet.{u}}
    (hu : u ∈ realsZF M) (hw : w ∈ fracCodeSet.{u}) :
    zfToReal M u ≤ (decodeFrac w : ℝ) ↔ ∀ z ∈ u, ZFSet.pair z w ∈ fracLtSet.{u} := by
  have huEq : realToZFSet.{u} (zfToReal M u) = u := realToZFSet_zfToReal hu
  refine ⟨fun hle z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [← huEq, mem_realToZFSet_iff] at hz
    refine pair_mem_fracLtSet_iff.mpr ⟨hz.1, hw, ?_⟩
    exact Rat.cast_lt.mp (hz.2.trans_le hle)
  · by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hmem : encodeRat.{u} q ∈ u :=
      huEq ▸ mem_realToZFSet_iff.mpr
        ⟨encodeRat_mem_fracCodeSet q, by simpa [decodeFrac_encodeRat] using hq2⟩
    have hltq := (pair_mem_fracLtSet_iff.mp (h _ hmem)).2.2
    rw [decodeFrac_encodeRat] at hltq
    exact not_lt_of_gt hq1 ((Rat.cast_lt (K := ℝ)).mpr hltq)

private lemma realToZFSet_add_realsZF_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {u v : ZFSet.{u}}
    (hu : u ∈ realsZF M) (hv : v ∈ realsZF M) :
    realToZFSet.{u} (zfToReal M u + zfToReal M v) ∈ realsZF M :=
  realToZFSet_mem_realsZF_iff.mpr
    (realToZFSet_add_mem hM (zfToReal_mem_M hu) (zfToReal_mem_M hv))

private lemma realToZFSet_sub_realsZF_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {u v : ZFSet.{u}}
    (hu : u ∈ realsZF M) (hv : v ∈ realsZF M) :
    realToZFSet.{u} (zfToReal M u - zfToReal M v) ∈ realsZF M :=
  realToZFSet_mem_realsZF_iff.mpr
    (realToZFSet_sub_mem hM (zfToReal_mem_M hu) (zfToReal_mem_M hv))

/-! ### 2. Internal Interval Covers, Outer Measure, and Carathéodory Measurability -/

/-- Set-theoretic sequence `f : ω → realsZF M × realsZF M` inside `M` representing countable open
intervals `(aₙ, bₙ)` with endpoints in `realsZF M`. -/
def IsZFIntervalSeq (M : ZFClass.{u}) (f : ZFSet.{u}) : Prop :=
  f ∈ M ∧ ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) f

theorem isZFIntervalSeq_iff {M : ZFClass.{u}} {f : ZFSet.{u}} :
    IsZFIntervalSeq M f ↔
      f ∈ M ∧ ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) f := by rfl

/-- Real endpoints `(aₙ, bₙ)` of the `n`-th interval of `f` (defaulting to `(0, 0)` when `f` is not
an interval sequence). -/
noncomputable def zfIntervalEndpoints (M : ZFClass.{u}) (f : ZFSet.{u}) (n : ℕ) : ℝ × ℝ :=
  @dite _ (IsZFIntervalSeq M f) (Classical.propDecidable _)
    (fun hf ↦
      have hex : ∃ a ∈ realsZF M, ∃ b ∈ realsZF M,
          ZFSet.pair (natZF n) (ZFSet.pair a b) ∈ f := by
        obtain ⟨p, hpm, _⟩ := hf.2.2 (natZF n) (mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩)
        obtain ⟨a, ha, b, hb, hp⟩ := ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mp (hf.2.1 hpm)).2
        exact ⟨a, ha, b, hb, hp ▸ hpm⟩
      (zfToReal M (Classical.choose hex),
        zfToReal M (Classical.choose (Classical.choose_spec hex).2)))
    (fun _ ↦ (0, 0))

theorem zfIntervalEndpoints_eq {M : ZFClass.{u}} {f a b : ZFSet.{u}} {n : ℕ}
    (hf : IsZFIntervalSeq M f) (ha : a ∈ realsZF M) (hb : b ∈ realsZF M)
    (hmem : ZFSet.pair (natZF n) (ZFSet.pair a b) ∈ f) :
    zfIntervalEndpoints M f n = (zfToReal M a, zfToReal M b) := by
  rw [zfIntervalEndpoints, dite_eq_left hf]
  have hex : ∃ a' ∈ realsZF M, ∃ b' ∈ realsZF M,
      ZFSet.pair (natZF n) (ZFSet.pair a' b') ∈ f := ⟨a, ha, b, hb, hmem⟩
  have hspec := (Classical.choose_spec (Classical.choose_spec hex).2).2
  have huniq := (hf.2.2 (natZF n) (mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩)).unique hspec hmem
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective huniq
  rfl

theorem exists_pair_mem_of_isZFIntervalSeq {M : ZFClass.{u}} {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) (n : ℕ) :
    ∃ a ∈ realsZF M, ∃ b ∈ realsZF M, ZFSet.pair (natZF n) (ZFSet.pair a b) ∈ f ∧
      zfIntervalEndpoints M f n = (zfToReal M a, zfToReal M b) := by
  obtain ⟨p, hpm, _⟩ := hf.2.2 (natZF n) (mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩)
  obtain ⟨a, ha, b, hb, hp⟩ := ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mp (hf.2.1 hpm)).2
  have hmem : ZFSet.pair (natZF n) (ZFSet.pair a b) ∈ f := hp ▸ hpm
  exact ⟨a, ha, b, hb, hmem, zfIntervalEndpoints_eq hf ha hb hmem⟩

/-- Length `max (bₙ - aₙ) 0` (as `ℝ≥0∞`) of the `n`-th interval of `f`. -/
noncomputable def zfIntervalTermLen (M : ZFClass.{u}) (f : ZFSet.{u}) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((zfIntervalEndpoints M f n).2 - (zfIntervalEndpoints M f n).1)

theorem zfIntervalTermLen_def (M : ZFClass.{u}) (f : ZFSet.{u}) (n : ℕ) :
    zfIntervalTermLen M f n =
      ENNReal.ofReal ((zfIntervalEndpoints M f n).2 - (zfIntervalEndpoints M f n).1) := by rfl

/-- Total length `∑' n, max (bₙ - aₙ) 0` of an interval sequence `f`. -/
noncomputable def zfIntervalSeqLength (M : ZFClass.{u}) (f : ZFSet.{u}) : ℝ≥0∞ :=
  ∑' n : ℕ, zfIntervalTermLen M f n

theorem zfIntervalSeqLength_def (M : ZFClass.{u}) (f : ZFSet.{u}) :
    zfIntervalSeqLength M f = ∑' n : ℕ, zfIntervalTermLen M f n := by rfl

/-- Predicate that `f` is an interval sequence in `M` covering `S ⊆ realsZF M`. -/
def IsZFIntervalCover (M : ZFClass.{u}) (S f : ZFSet.{u}) : Prop :=
  S ⊆ realsZF M ∧ IsZFIntervalSeq M f ∧
    ∀ u ∈ S, ∃ n : ℕ,
      (zfIntervalEndpoints M f n).1 < zfToReal M u ∧
      zfToReal M u < (zfIntervalEndpoints M f n).2

theorem isZFIntervalCover_iff {M : ZFClass.{u}} {S f : ZFSet.{u}} :
    IsZFIntervalCover M S f ↔
      S ⊆ realsZF M ∧ IsZFIntervalSeq M f ∧
        ∀ u ∈ S, ∃ n : ℕ,
          (zfIntervalEndpoints M f n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M f n).2 := by rfl

/-- Choice-free Lebesgue outer measure of `S` computed from interval covers in `M`. -/
noncomputable def zfLebesgueOuterMeasure (M : ZFClass.{u}) (S : ZFSet.{u}) : ℝ≥0∞ :=
  ⨅ (f : ZFSet.{u}) (_ : IsZFIntervalCover M S f), zfIntervalSeqLength M f

theorem zfLebesgueOuterMeasure_def (M : ZFClass.{u}) (S : ZFSet.{u}) :
    zfLebesgueOuterMeasure M S =
      ⨅ (f : ZFSet.{u}) (_ : IsZFIntervalCover M S f), zfIntervalSeqLength M f := by rfl

/-- Carathéodory Lebesgue measurability of `S ⊆ realsZF M` inside `M`. -/
def IsZFLebesgueMeasurable (M : ZFClass.{u}) (S : ZFSet.{u}) : Prop :=
  S ∈ M ∧ S ⊆ realsZF M ∧
    ∀ T ∈ M, T ⊆ realsZF M →
      zfLebesgueOuterMeasure M T =
        zfLebesgueOuterMeasure M (T ∩ S) + zfLebesgueOuterMeasure M (T \ S)

theorem isZFLebesgueMeasurable_iff {M : ZFClass.{u}} {S : ZFSet.{u}} :
    IsZFLebesgueMeasurable M S ↔
      S ∈ M ∧ S ⊆ realsZF M ∧
        ∀ T ∈ M, T ⊆ realsZF M →
          zfLebesgueOuterMeasure M T =
            zfLebesgueOuterMeasure M (T ∩ S) + zfLebesgueOuterMeasure M (T \ S) := by rfl

/-- Open interval `{u ∈ realsZF M | a < u < b}` inside `realsZF M`. -/
noncomputable def zfOpenInterval (M : ZFClass.{u}) (a b : ℝ) : ZFSet.{u} :=
  (realsZF M).sep fun u ↦ a < zfToReal M u ∧ zfToReal M u < b

/-- Closed interval `{u ∈ realsZF M | a ≤ u ≤ b}` inside `realsZF M`. -/
noncomputable def zfClosedInterval (M : ZFClass.{u}) (a b : ℝ) : ZFSet.{u} :=
  (realsZF M).sep fun u ↦ a ≤ zfToReal M u ∧ zfToReal M u ≤ b

/-- $\sigma$-finite Lebesgue measure of `S` in `M` defined by `⨆ N : ℕ, λ*_M(S ∩ (-N, N))`. -/
noncomputable def zfLebesgueMeasure (M : ZFClass.{u}) (S : ZFSet.{u}) : ℝ≥0∞ :=
  ⨆ N : ℕ, zfLebesgueOuterMeasure M (S ∩ zfOpenInterval M (-(N : ℝ)) (N : ℝ))

theorem zfLebesgueMeasure_def (M : ZFClass.{u}) (S : ZFSet.{u}) :
    zfLebesgueMeasure M S =
      ⨆ N : ℕ, zfLebesgueOuterMeasure M (S ∩ zfOpenInterval M (-(N : ℝ)) (N : ℝ)) := by rfl

/-- Translate `{u ∈ realsZF M | ∃ v ∈ S, u = v + t}` of `S` by `t : ℝ` inside `M`. -/
noncomputable def zfTranslate (M : ZFClass.{u}) (S : ZFSet.{u}) (t : ℝ) : ZFSet.{u} :=
  (realsZF M).sep fun u ↦
    ∃ v ∈ S, v ∈ realsZF M ∧ zfToReal M v + t = zfToReal M u

@[simp] theorem mem_zfOpenInterval_iff {M : ZFClass.{u}} {a b : ℝ} {u : ZFSet.{u}} :
    u ∈ zfOpenInterval M a b ↔ u ∈ realsZF M ∧ a < zfToReal M u ∧ zfToReal M u < b :=
  ZFSet.mem_sep

@[simp] theorem mem_zfClosedInterval_iff {M : ZFClass.{u}} {a b : ℝ} {u : ZFSet.{u}} :
    u ∈ zfClosedInterval M a b ↔ u ∈ realsZF M ∧ a ≤ zfToReal M u ∧ zfToReal M u ≤ b :=
  ZFSet.mem_sep

theorem zfOpenInterval_sub_realsZF {M : ZFClass.{u}} {a b : ℝ} :
    zfOpenInterval M a b ⊆ realsZF M :=
  fun _ h ↦ (mem_zfOpenInterval_iff.mp h).1

theorem zfClosedInterval_sub_realsZF {M : ZFClass.{u}} {a b : ℝ} :
    zfClosedInterval M a b ⊆ realsZF M :=
  fun _ h ↦ (mem_zfClosedInterval_iff.mp h).1

theorem zfOpenInterval_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {a b : ℝ}
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) :
    zfOpenInterval M a b ∈ M := by
  let htr := hM.isTransitiveClass
  have hrM : realsZF M ∈ M := realsZF_mem hM
  have haR := realToZFSet_mem_realsZF_iff.mpr ha
  have hbR := realToZFSet_mem_realsZF_iff.mpr hb
  have hEq : zfOpenInterval M a b = (realsZF M).sep fun u ↦
      (∃ w ∈ u, w ∉ realToZFSet.{u} a) ∧ (∃ w ∈ realToZFSet.{u} b, w ∉ u) := by
    ext u; simp only [zfOpenInterval, ZFSet.mem_sep]
    refine and_congr_right fun hu ↦ ?_
    rw [← zfToReal_lt_iff haR hu, ← zfToReal_lt_iff hu hbR,
      zfToReal_realToZFSet ha, zfToReal_realToZFSet hb]
  rw [hEq]; refine lzfSep_mem hM hrM ?_
  exact ((lzfVar 0).bex htr ((lzfVar 0).mem (lzfConst ha)).not).and
    ((lzfConst hb).bex htr ((lzfVar 0).mem (lzfVar 1)).not)

theorem zfClosedInterval_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {a b : ℝ}
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) :
    zfClosedInterval M a b ∈ M := by
  let htr := hM.isTransitiveClass
  have hrM : realsZF M ∈ M := realsZF_mem hM
  have haR := realToZFSet_mem_realsZF_iff.mpr ha
  have hbR := realToZFSet_mem_realsZF_iff.mpr hb
  have hEq : zfClosedInterval M a b = (realsZF M).sep fun u ↦
      realToZFSet.{u} a ⊆ u ∧ u ⊆ realToZFSet.{u} b := by
    ext u; simp only [zfClosedInterval, ZFSet.mem_sep]
    refine and_congr_right fun hu ↦ ?_
    rw [← zfToReal_le_iff haR hu, ← zfToReal_le_iff hu hbR,
      zfToReal_realToZFSet ha, zfToReal_realToZFSet hb]
  rw [hEq]; exact lzfSep_mem hM hrM (((lzfConst ha).sub hM (lzfVar 0)).and
    ((lzfVar 0).sub hM (lzfConst hb)))

theorem zfTranslate_sub_realsZF {M : ZFClass.{u}} {S : ZFSet.{u}} {t : ℝ} :
    zfTranslate M S t ⊆ realsZF M :=
  fun _ h ↦ (ZFSet.mem_sep.mp h).1

theorem mem_zfTranslate_iff {M : ZFClass.{u}} {S : ZFSet.{u}} {t : ℝ} {u : ZFSet.{u}}
    (hS : S ⊆ realsZF M) :
    u ∈ zfTranslate M S t ↔
      u ∈ realsZF M ∧ ∃ v ∈ S, zfToReal M v + t = zfToReal M u := by
  rw [zfTranslate, ZFSet.mem_sep]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨v, hvS, _, h⟩ ↦ ⟨v, hvS, h⟩, fun ⟨v, hvS, h⟩ ↦ ⟨v, hvS, hS hvS, h⟩⟩

theorem zfTranslate_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {S : ZFSet.{u}} (hSM : S ∈ M)
    (hS : S ⊆ realsZF M) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    zfTranslate M S t ∈ M := by
  let htr := hM.isTransitiveClass
  have hrM : realsZF M ∈ M := realsZF_mem hM
  have hraddM : realAddSet M ∈ M := realAddSet_mem hM
  have hEq : zfTranslate M S t = (realsZF M).sep fun u ↦
      ∃ v ∈ S, ZFSet.pair (ZFSet.pair v (realToZFSet.{u} t)) u ∈ realAddSet M := by
    ext u; rw [zfTranslate, ZFSet.mem_sep, ZFSet.mem_sep]
    refine and_congr_right fun hu ↦ exists_congr fun v ↦ and_congr_right fun hvS ↦ ?_
    have hvR := hS hvS
    have hvM := zfToReal_mem_M hvR
    have huM := zfToReal_mem_M hu
    constructor
    · rintro ⟨_, hEq⟩
      rw [← realToZFSet_zfToReal hvR, ← realToZFSet_zfToReal hu]
      exact (pair_mem_realAddSet_iff hvM ht huM).mpr hEq
    · intro hadd
      rw [← realToZFSet_zfToReal hvR, ← realToZFSet_zfToReal hu] at hadd
      exact ⟨hvR, (pair_mem_realAddSet_iff hvM ht huM).mp hadd⟩
  rw [hEq]; refine lzfSep_mem hM hrM ?_
  exact (lzfConst hSM).bex htr
    ((((lzfVar 0).pair hM (lzfConst ht)).pair hM (lzfVar 1)).mem (lzfConst hraddM))

theorem zfLebesgueOuterMeasure_mono {M : ZFClass.{u}} {S₁ S₂ : ZFSet.{u}} (hsub : S₁ ⊆ S₂) :
    zfLebesgueOuterMeasure M S₁ ≤ zfLebesgueOuterMeasure M S₂ := by
  refine le_iInf₂ fun f hf ↦ iInf₂_le f ⟨hsub.trans hf.1, hf.2.1, fun u hu ↦ hf.2.2 u (hsub hu)⟩

theorem zfLebesgueMeasure_mono {M : ZFClass.{u}} {S₁ S₂ : ZFSet.{u}} (hsub : S₁ ⊆ S₂) :
    zfLebesgueMeasure M S₁ ≤ zfLebesgueMeasure M S₂ :=
  iSup_mono fun _ ↦ zfLebesgueOuterMeasure_mono fun _ hx ↦
    ZFSet.mem_inter.mpr ⟨hsub (ZFSet.mem_inter.mp hx).1, (ZFSet.mem_inter.mp hx).2⟩

/-! ### 3. Sequence Constructions in `M` and Carathéodory Closure -/

private lemma zfEmptySeq_exists (hM : M.IsZFModel) :
    ∃ f, IsZFIntervalSeq M f ∧ zfIntervalSeqLength M f = 0 ∧ IsZFIntervalCover M ∅ f := by
  let hrud := hM.isRudimentaryClosed
  have hz0 : realToZFSet.{u} 0 ∈ M := by simpa using realToZFSet_ratCast_mem hM 0
  have hz0R : realToZFSet.{u} 0 ∈ realsZF M := realToZFSet_mem_realsZF_iff.mpr hz0
  let p0 : ZFSet.{u} := ZFSet.pair (realToZFSet.{u} 0) (realToZFSet.{u} 0)
  let f : ZFSet.{u} := ZFSet.omega.prod {p0}
  have hfM : f ∈ M := hrud.prod_mem hrud.omega_mem (hrud.singleton_mem (hrud.pair_mem hz0 hz0))
  have hfunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) f := by
    refine ⟨fun x hx ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp hx
      rw [ZFSet.mem_singleton] at hv; subst hv
      exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.pair_mem_prod.mpr ⟨hz0R, hz0R⟩⟩
    · refine ⟨p0, ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_singleton.mpr rfl⟩, fun y hy ↦ ?_⟩
      exact ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2
  have hf : IsZFIntervalSeq M f := ⟨hfM, hfunc⟩
  have hlen : zfIntervalSeqLength M f = 0 := by
    have hterm : ∀ n : ℕ, zfIntervalTermLen M f n = 0 := fun n ↦ by
      have hm : ZFSet.pair (natZF n) p0 ∈ f :=
        ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
          ZFSet.mem_singleton.mpr rfl⟩
      rw [zfIntervalTermLen, zfIntervalEndpoints_eq hf hz0R hz0R hm, sub_self, ENNReal.ofReal_zero]
    simp [zfIntervalSeqLength, hterm]
  exact ⟨f, hf, hlen, ⟨fun _ h ↦ absurd h (ZFSet.notMem_empty _), hf,
    fun _ h ↦ absurd h (ZFSet.notMem_empty _)⟩⟩

@[simp] theorem zfLebesgueOuterMeasure_empty (hM : M.IsZFModel) :
    zfLebesgueOuterMeasure M ∅ = 0 := by
  obtain ⟨f, _, hlen, hcov⟩ := zfEmptySeq_exists hM
  exact le_antisymm ((iInf₂_le f hcov).trans_eq hlen) zero_le

@[simp] theorem zfLebesgueMeasure_empty (hM : M.IsZFModel) :
    zfLebesgueMeasure M ∅ = 0 := by
  simp [zfLebesgueMeasure, zfLebesgueOuterMeasure_empty hM]

lemma singleIntervalSeq_exists (hM : M.IsZFModel) {a b : ℝ}
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) :
    ∃ f, IsZFIntervalSeq M f ∧
      zfIntervalSeqLength M f = ENNReal.ofReal (b - a) ∧
      IsZFIntervalCover M (zfOpenInterval M a b) f := by
  let hrud := hM.isRudimentaryClosed
  have haR := realToZFSet_mem_realsZF_iff.mpr ha
  have hbR := realToZFSet_mem_realsZF_iff.mpr hb
  have hz0 : realToZFSet.{u} 0 ∈ M := by simpa using realToZFSet_ratCast_mem hM 0
  have hz0R := realToZFSet_mem_realsZF_iff.mpr hz0
  let p0 : ZFSet.{u} := ZFSet.pair (realToZFSet.{u} 0) (realToZFSet.{u} 0)
  let pab : ZFSet.{u} := ZFSet.pair (realToZFSet.{u} a) (realToZFSet.{u} b)
  let f : ZFSet.{u} := insert (ZFSet.pair ∅ pab) ((ZFSet.omega \ {∅}).prod {p0})
  have hfM : f ∈ M := hrud.insert_mem (hrud.pair_mem hrud.empty_mem (hrud.pair_mem ha hb))
    (hrud.prod_mem (hrud.sdiff_mem hrud.omega_mem (hrud.singleton_mem hrud.empty_mem))
      (hrud.singleton_mem (hrud.pair_mem hz0 hz0)))
  have hfunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) f := by
    refine ⟨fun x hx ↦ ?_, fun k hk ↦ ?_⟩
    · rw [ZFSet.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨0, natZF_zero.symm⟩,
          ZFSet.pair_mem_prod.mpr ⟨haR, hbR⟩⟩
      · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp hx
        rw [ZFSet.mem_singleton] at hv; subst hv
        exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_sdiff.mp hu).1,
          ZFSet.pair_mem_prod.mpr ⟨hz0R, hz0R⟩⟩
    · by_cases hk0 : k = ∅
      · subst hk0
        refine ⟨pab, ZFSet.mem_insert_iff.mpr (Or.inl rfl), fun y hy ↦ ?_⟩
        dsimp only at hy
        rw [ZFSet.mem_insert_iff] at hy
        rcases hy with hy | hy
        · exact (ZFSet.pair_injective hy).2
        · obtain ⟨u, hu, _, _, hEq⟩ := ZFSet.mem_prod.mp hy
          have := (ZFSet.pair_injective hEq).1
          exact absurd this.symm (mt ZFSet.mem_singleton.mpr (ZFSet.mem_sdiff.mp hu).2)
      · refine ⟨p0, ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_sdiff.mpr ⟨hk, fun hm ↦ hk0 (ZFSet.mem_singleton.mp hm)⟩,
            ZFSet.mem_singleton.mpr rfl⟩)), fun y hy ↦ ?_⟩
        dsimp only at hy
        rw [ZFSet.mem_insert_iff] at hy
        rcases hy with hy | hy
        · exact absurd (ZFSet.pair_injective hy).1 hk0
        · exact ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2
  have hf : IsZFIntervalSeq M f := ⟨hfM, hfunc⟩
  have h0 : zfIntervalEndpoints M f 0 = (a, b) := by
    have hm : ZFSet.pair (natZF 0) pab ∈ f := by
      rw [natZF_zero]; exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
    rw [zfIntervalEndpoints_eq hf haR hbR hm, zfToReal_realToZFSet ha, zfToReal_realToZFSet hb]
  have hsucc : ∀ n : ℕ, zfIntervalEndpoints M f (n + 1) = (0, 0) := fun n ↦ by
    have hm : ZFSet.pair (natZF (n + 1)) p0 ∈ f := ZFSet.mem_insert_iff.mpr (Or.inr
      (ZFSet.pair_mem_prod.mpr ⟨mem_omega_sdiff_zero_iff.mpr ⟨n + 1, Nat.succ_ne_zero n, rfl⟩,
        ZFSet.mem_singleton.mpr rfl⟩))
    rw [zfIntervalEndpoints_eq hf hz0R hz0R hm, zfToReal_realToZFSet hz0]
  have hlen : zfIntervalSeqLength M f = ENNReal.ofReal (b - a) := by
    rw [zfIntervalSeqLength, tsum_eq_add_tsum_ite 0]
    have h0' : zfIntervalTermLen M f 0 = ENNReal.ofReal (b - a) := by
      rw [zfIntervalTermLen, h0]
    have htail : (∑' n : ℕ, if n = 0 then 0 else zfIntervalTermLen M f n) = 0 := by
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      split_ifs with hn
      · rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [zfIntervalTermLen, hsucc k, sub_self, ENNReal.ofReal_zero]
    rw [h0']
    convert (congrArg (ENNReal.ofReal (b - a) + ·) htail).trans (add_zero _)
  refine ⟨f, hf, hlen, zfOpenInterval_sub_realsZF, hf, fun u hu ↦ ?_⟩
  obtain ⟨_, ha', hb'⟩ := mem_zfOpenInterval_iff.mp hu
  exact ⟨0, by rw [h0]; exact ⟨ha', hb'⟩⟩

private lemma interleaveSeq_exists (hM : M.IsZFModel) {f g : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) (hg : IsZFIntervalSeq M g) :
    ∃ h, IsZFIntervalSeq M h ∧
      zfIntervalSeqLength M h = zfIntervalSeqLength M f + zfIntervalSeqLength M g ∧
      ∀ n : ℕ, zfIntervalEndpoints M h (2 * n) = zfIntervalEndpoints M f n ∧
        zfIntervalEndpoints M h (2 * n + 1) = zfIntervalEndpoints M g n := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have haddM := natAddSet_mem hM
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  let h : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ k ∈ ZFSet.omega, ∃ t ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair k k) t ∈ natAddSet ∧
      ((∃ p ∈ (realsZF M).prod (realsZF M),
          np = ZFSet.pair t p ∧ ZFSet.pair k p ∈ f) ∨
       (∃ p ∈ (realsZF M).prod (realsZF M),
          np = ZFSet.pair (insert t t) p ∧ ZFSet.pair k p ∈ g))
  have hhM : h ∈ M := lzfSep_mem hM hdomM <|
    (lzfConst hωM).bex htr <| (lzfConst hωM).bex htr <|
      ((((lzfVar 1).pair hM (lzfVar 1)).pair hM (lzfVar 0)).mem (lzfConst haddM)).and <|
        ((lzfConst (hrud.prod_mem hrM hrM)).bex htr <|
          ((lzfVar 3).eq ((lzfVar 1).pair hM (lzfVar 0))).and
            (((lzfVar 2).pair hM (lzfVar 0)).mem (lzfConst hf.1))).or
        ((lzfConst (hrud.prod_mem hrM hrM)).bex htr <|
          ((lzfVar 3).eq (((lzfVar 1).succ hM).pair hM (lzfVar 0))).and
            (((lzfVar 2).pair hM (lzfVar 0)).mem (lzfConst hg.1)))
  have hfunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) h := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨p, hpf, _⟩ := hf.2.2 (natZF k) (mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩)
      have hpR : p ∈ (realsZF M).prod (realsZF M) := (ZFSet.pair_mem_prod.mp (hf.2.1 hpf)).2
      refine ⟨p, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hpR⟩,
        natZF k, mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩,
        natZF (2 * k), mem_omega_iff_exists_natZF.mpr ⟨2 * k, rfl⟩,
        pair_mem_natAddSet_iff.mpr (by omega), Or.inl ⟨p, hpR, rfl, hpf⟩⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, xk, hxk, xt, hxt, hadd, hcases⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨k', rfl⟩ := mem_omega_iff_exists_natZF.mp hxk
      obtain ⟨t', rfl⟩ := mem_omega_iff_exists_natZF.mp hxt
      have ht' := pair_mem_natAddSet_iff.mp hadd
      rcases hcases with ⟨p', _, hEq, hpf'⟩ | ⟨p', _, hEq, _⟩
      · obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
        have hk_eq : k' = k := by have := natZF_injective hnEq; omega
        subst k'
        exact (hf.2.2 (natZF k) (mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩)).unique hpf' hpf
      · rw [← natZF_succ] at hEq
        have := natZF_injective (ZFSet.pair_injective hEq).1
        omega
    · obtain ⟨p, hpg, _⟩ := hg.2.2 (natZF k) (mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩)
      have hpR : p ∈ (realsZF M).prod (realsZF M) := (ZFSet.pair_mem_prod.mp (hg.2.1 hpg)).2
      refine ⟨p, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hpR⟩,
        natZF k, mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩,
        natZF (2 * k), mem_omega_iff_exists_natZF.mpr ⟨2 * k, rfl⟩,
        pair_mem_natAddSet_iff.mpr (by omega), Or.inr ⟨p, hpR, by rw [← natZF_succ], hpg⟩⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨_, xk, hxk, xt, hxt, hadd, hcases⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨k', rfl⟩ := mem_omega_iff_exists_natZF.mp hxk
      obtain ⟨t', rfl⟩ := mem_omega_iff_exists_natZF.mp hxt
      have ht' := pair_mem_natAddSet_iff.mp hadd
      rcases hcases with ⟨p', _, hEq, _⟩ | ⟨p', _, hEq, hpg'⟩
      · have := natZF_injective (ZFSet.pair_injective hEq).1; omega
      · rw [← natZF_succ] at hEq
        obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
        have hk_eq : k' = k := by have := natZF_injective hnEq; omega
        subst k'
        exact (hg.2.2 (natZF k) (mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩)).unique hpg' hpg
  have hh : IsZFIntervalSeq M h := ⟨hhM, hfunc⟩
  have hend : ∀ n : ℕ, zfIntervalEndpoints M h (2 * n) = zfIntervalEndpoints M f n ∧
      zfIntervalEndpoints M h (2 * n + 1) = zfIntervalEndpoints M g n := fun n ↦ by
    constructor
    · obtain ⟨a, ha, b, hb, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
      have hmem' : ZFSet.pair (natZF (2 * n)) (ZFSet.pair a b) ∈ h :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨_, rfl⟩,
          ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
          natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
          natZF (2 * n), mem_omega_iff_exists_natZF.mpr ⟨2 * n, rfl⟩,
          pair_mem_natAddSet_iff.mpr (by omega),
          Or.inl ⟨_, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, rfl, hmem⟩⟩
      rw [zfIntervalEndpoints_eq hh ha hb hmem', hEq]
    · obtain ⟨a, ha, b, hb, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hg n
      have hmem' : ZFSet.pair (natZF (2 * n + 1)) (ZFSet.pair a b) ∈ h :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨_, rfl⟩,
          ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
          natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
          natZF (2 * n), mem_omega_iff_exists_natZF.mpr ⟨2 * n, rfl⟩,
          pair_mem_natAddSet_iff.mpr (by omega),
          Or.inr ⟨_, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, by rw [← natZF_succ], hmem⟩⟩
      rw [zfIntervalEndpoints_eq hh ha hb hmem', hEq]
  have hlen : zfIntervalSeqLength M h = zfIntervalSeqLength M f + zfIntervalSeqLength M g := by
    rw [zfIntervalSeqLength, ← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
    simp_rw [zfIntervalTermLen, fun n ↦ (hend n).1, fun n ↦ (hend n).2]
    rfl
  exact ⟨h, hh, hlen, hend⟩

theorem zfLebesgueOuterMeasure_union_le (hM : M.IsZFModel) (S₁ S₂ : ZFSet.{u}) :
    zfLebesgueOuterMeasure M (S₁ ∪ S₂) ≤
      zfLebesgueOuterMeasure M S₁ + zfLebesgueOuterMeasure M S₂ := by
  by_cases h1 : zfLebesgueOuterMeasure M S₁ = ⊤
  · simp [h1]
  by_cases h2 : zfLebesgueOuterMeasure M S₂ = ⊤
  · simp [h2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  have hlt1 : (⨅ f, ⨅ (_ : IsZFIntervalCover M S₁ f), zfIntervalSeqLength M f) <
      zfLebesgueOuterMeasure M S₁ + δ := ENNReal.lt_add_right h1 hδ.ne'
  have hlt2 : (⨅ g, ⨅ (_ : IsZFIntervalCover M S₂ g), zfIntervalSeqLength M g) <
      zfLebesgueOuterMeasure M S₂ + δ := ENNReal.lt_add_right h2 hδ.ne'
  simp only [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨f, hfcov, hflen⟩ := hlt1
  obtain ⟨g, hgcov, hglen⟩ := hlt2
  obtain ⟨h, hh, hhlen, hend⟩ := interleaveSeq_exists hM hfcov.2.1 hgcov.2.1
  have hhcov : IsZFIntervalCover M (S₁ ∪ S₂) h := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_union.mp hx).elim (fun h' ↦ hfcov.1 h') (fun h' ↦ hgcov.1 h'),
      hh, fun u hu ↦ ?_⟩
    rcases ZFSet.mem_union.mp hu with hu1 | hu2
    · obtain ⟨n, hn⟩ := hfcov.2.2 u hu1
      exact ⟨2 * n, by rwa [(hend n).1]⟩
    · obtain ⟨n, hn⟩ := hgcov.2.2 u hu2
      exact ⟨2 * n + 1, by rwa [(hend n).2]⟩
  calc zfLebesgueOuterMeasure M (S₁ ∪ S₂)
      ≤ zfIntervalSeqLength M h := iInf₂_le h hhcov
    _ = zfIntervalSeqLength M f + zfIntervalSeqLength M g := hhlen
    _ ≤ (zfLebesgueOuterMeasure M S₁ + δ) + (zfLebesgueOuterMeasure M S₂ + δ) :=
        add_le_add hflen.le hglen.le
    _ = zfLebesgueOuterMeasure M S₁ + zfLebesgueOuterMeasure M S₂ + ε := by
        have h2d : δ + δ = (ε : ℝ≥0∞) := ENNReal.add_halves (ε : ℝ≥0∞)
        rw [add_assoc, add_left_comm δ (zfLebesgueOuterMeasure M S₂) δ, ← add_assoc, h2d,
          add_assoc]

private lemma translateSeq_exists (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    ∃ g, IsZFIntervalSeq M g ∧
      zfIntervalSeqLength M g = zfIntervalSeqLength M f ∧
      ∀ n : ℕ, zfIntervalEndpoints M g n =
        ((zfIntervalEndpoints M f n).1 + t, (zfIntervalEndpoints M f n).2 + t) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have hraddM := realAddSet_mem hM
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  let g : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ n ∈ ZFSet.omega, ∃ a ∈ realsZF M, ∃ b ∈ realsZF M,
      ∃ a' ∈ realsZF M, ∃ b' ∈ realsZF M,
        np = ZFSet.pair n (ZFSet.pair a' b') ∧ ZFSet.pair n (ZFSet.pair a b) ∈ f ∧
        ZFSet.pair (ZFSet.pair a (realToZFSet.{u} t)) a' ∈ realAddSet M ∧
        ZFSet.pair (ZFSet.pair b (realToZFSet.{u} t)) b' ∈ realAddSet M
  have hgM : g ∈ M := lzfSep_mem hM hdomM <|
    (lzfConst hωM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
      (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
        ((lzfVar 5).eq ((lzfVar 4).pair hM ((lzfVar 1).pair hM (lzfVar 0)))).and <|
        (((lzfVar 4).pair hM ((lzfVar 3).pair hM (lzfVar 2))).mem (lzfConst hf.1)).and <|
        ((((lzfVar 3).pair hM (lzfConst ht)).pair hM (lzfVar 1)).mem (lzfConst hraddM)).and
          ((((lzfVar 2).pair hM (lzfConst ht)).pair hM (lzfVar 0)).mem (lzfConst hraddM))
  have hfunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) g := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hk
    obtain ⟨a, haR, b, hbR, hmem, _⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
    have haM := (mem_realsZF_iff.mp haR).1
    have hbM := (mem_realsZF_iff.mp hbR).1
    let a' := realToZFSet.{u} (zfToReal M a + t)
    let b' := realToZFSet.{u} (zfToReal M b + t)
    have ha'M : a' ∈ M := realToZFSet_add_mem hM (zfToReal_mem_M haR) ht
    have hb'M : b' ∈ M := realToZFSet_add_mem hM (zfToReal_mem_M hbR) ht
    have ha'R := realToZFSet_mem_realsZF_iff.mpr ha'M
    have hb'R := realToZFSet_mem_realsZF_iff.mpr hb'M
    refine ⟨ZFSet.pair a' b', ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hk, ZFSet.pair_mem_prod.mpr ⟨ha'R, hb'R⟩⟩,
      natZF n, hk, a, haR, b, hbR, a', ha'R, b', hb'R, rfl, hmem,
      (by rw [← realToZFSet_zfToReal haR]
          exact (pair_mem_realAddSet_iff (zfToReal_mem_M haR) ht ha'M).mpr rfl),
      (by rw [← realToZFSet_zfToReal hbR]
          exact (pair_mem_realAddSet_iff (zfToReal_mem_M hbR) ht hb'M).mpr rfl)⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, _, _, a₁, ha₁R, b₁, hb₁R, a₁', ha₁'R, b₁', hb₁'R, hEq, hmem₁, haddA, haddB⟩ :=
      ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    have hpeq := (hf.2.2 (natZF n) hk).unique (hnEq ▸ hmem₁) hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
    have ha₁'Eq : zfToReal M a₁' = zfToReal M a₁ + t := by
      have := (pair_mem_realAddSet_iff (zfToReal_mem_M ha₁R) ht (zfToReal_mem_M ha₁'R)).mp
      rw [realToZFSet_zfToReal ha₁R, realToZFSet_zfToReal ha₁'R] at this
      exact (this haddA).symm
    have hb₁'Eq : zfToReal M b₁' = zfToReal M b₁ + t := by
      have := (pair_mem_realAddSet_iff (zfToReal_mem_M hb₁R) ht (zfToReal_mem_M hb₁'R)).mp
      rw [realToZFSet_zfToReal hb₁R, realToZFSet_zfToReal hb₁'R] at this
      exact (this haddB).symm
    rw [← realToZFSet_zfToReal ha₁'R, ← realToZFSet_zfToReal hb₁'R, ha₁'Eq, hb₁'Eq]
  have hg : IsZFIntervalSeq M g := ⟨hgM, hfunc⟩
  have hend : ∀ n : ℕ, zfIntervalEndpoints M g n =
      ((zfIntervalEndpoints M f n).1 + t, (zfIntervalEndpoints M f n).2 + t) := fun n ↦ by
    obtain ⟨a, haR, b, hbR, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
    let a' := realToZFSet.{u} (zfToReal M a + t)
    let b' := realToZFSet.{u} (zfToReal M b + t)
    have ha'M : a' ∈ M := realToZFSet_add_mem hM (zfToReal_mem_M haR) ht
    have hb'M : b' ∈ M := realToZFSet_add_mem hM (zfToReal_mem_M hbR) ht
    have ha'R := realToZFSet_mem_realsZF_iff.mpr ha'M
    have hb'R := realToZFSet_mem_realsZF_iff.mpr hb'M
    have hmem' : ZFSet.pair (natZF n) (ZFSet.pair a' b') ∈ g := ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
        ZFSet.pair_mem_prod.mpr ⟨ha'R, hb'R⟩⟩,
        natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩, a, haR, b, hbR, a', ha'R, b', hb'R, rfl,
        hmem,
        (by rw [← realToZFSet_zfToReal haR]
            exact (pair_mem_realAddSet_iff (zfToReal_mem_M haR) ht ha'M).mpr rfl),
        (by rw [← realToZFSet_zfToReal hbR]
            exact (pair_mem_realAddSet_iff (zfToReal_mem_M hbR) ht hb'M).mpr rfl)⟩
    rw [zfIntervalEndpoints_eq hg ha'R hb'R hmem', hEq,
      zfToReal_realToZFSet ha'M, zfToReal_realToZFSet hb'M]
  have hlen : zfIntervalSeqLength M g = zfIntervalSeqLength M f := by
    simp_rw [zfIntervalSeqLength, zfIntervalTermLen, hend, add_sub_add_right_eq_sub]
  exact ⟨g, hg, hlen, hend⟩

private lemma zfLebesgueOuterMeasure_zfTranslate_le (hM : M.IsZFModel) {S : ZFSet.{u}}
    (hS : S ⊆ realsZF M) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    zfLebesgueOuterMeasure M (zfTranslate M S t) ≤ zfLebesgueOuterMeasure M S := by
  refine le_iInf₂ fun f hfcov ↦ ?_
  obtain ⟨g, hg, hglen, hend⟩ := translateSeq_exists hM hfcov.2.1 ht
  refine (iInf₂_le g ⟨zfTranslate_sub_realsZF, hg, fun u hu ↦ ?_⟩).trans_eq hglen
  obtain ⟨_, v, hvS, hvEq⟩ := (mem_zfTranslate_iff hS).mp hu
  obtain ⟨n, hvn⟩ := hfcov.2.2 v hvS
  refine ⟨n, ?_⟩
  rw [hend n, ← hvEq]
  exact ⟨by linarith, by linarith⟩

theorem zfLebesgueOuterMeasure_zfTranslate (hM : M.IsZFModel) {S : ZFSet.{u}}
    (hS : S ⊆ realsZF M) {t : ℝ} (ht : realToZFSet.{u} t ∈ M) :
    zfLebesgueOuterMeasure M (zfTranslate M S t) = zfLebesgueOuterMeasure M S := by
  refine le_antisymm (zfLebesgueOuterMeasure_zfTranslate_le hM hS ht) ?_
  have htneg : realToZFSet.{u} (-t) ∈ M := realToZFSet_neg_mem hM ht
  have hEq : S = zfTranslate M (zfTranslate M S t) (-t) := by
    ext v; rw [mem_zfTranslate_iff zfTranslate_sub_realsZF]
    refine ⟨fun hvS ↦ ⟨hS hvS, realToZFSet.{u} (zfToReal M v + t), ?_, ?_⟩, ?_⟩
    · rw [mem_zfTranslate_iff hS]
      refine ⟨realToZFSet_mem_realsZF_iff.mpr (realToZFSet_add_mem hM (zfToReal_mem_M (hS hvS)) ht),
        v, hvS, (zfToReal_realToZFSet (realToZFSet_add_mem hM (zfToReal_mem_M (hS hvS)) ht)).symm⟩
    · rw [zfToReal_realToZFSet (realToZFSet_add_mem hM (zfToReal_mem_M (hS hvS)) ht)]
      ring
    · rintro ⟨hvR, u, hu, hEq'⟩
      obtain ⟨_, w, hwS, hwEq⟩ := (mem_zfTranslate_iff hS).mp hu
      have : zfToReal M w = zfToReal M v := by linarith
      rwa [zfToReal_injOn (hS hwS) hvR this] at hwS
  conv_lhs => rw [hEq]
  exact zfLebesgueOuterMeasure_zfTranslate_le hM zfTranslate_sub_realsZF htneg

private lemma interval_split_real_bound {a b c d δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    max (min d b - max c a) 0 + max (min d (a + δ) - c) 0 + max (d - max c (b - δ)) 0 ≤
      max (d - c) 0 + 2 * δ := by
  have h1 : max (min d (a + δ) - c) 0 ≤ max (min d a - c) 0 + δ := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have h2 : max (d - max c (b - δ)) 0 ≤ max (d - max c b) 0 + δ := by
    simp only [max_def]; split_ifs <;> linarith
  have h3 : max (min d b - max c a) 0 + max (min d a - c) 0 + max (d - max c b) 0 ≤
      max (d - c) 0 := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  linarith

private lemma sum_range_telescope_inv (K : ℕ) :
    (∑ n ∈ Finset.range K, ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (n + 2 : ℝ)))) =
      ENNReal.ofReal (1 - 1 / ((K + 1 : ℝ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add]
    · congr 1
      have h1 : (0 : ℝ) < K + 1 := by positivity
      have h2 : (0 : ℝ) < K + 2 := by positivity
      field_simp; push_cast; ring
    · exact sub_nonneg.mpr (div_le_self zero_le_one (by linarith))
    · positivity

private lemma tsum_telescope_inv_le_one :
    (∑' n : ℕ, ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (n + 2 : ℝ)))) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K ↦ ?_
  rw [sum_range_telescope_inv K, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) < 1 / ((K + 1 : ℝ)) by positivity])

private lemma cutOfCodeSet_isDef (hM : M.IsZFModel) :
    ZFClass.IsDef M 2 fun xs ↦
      ∀ w ∈ fracCodeSet.{u}, w ∈ (xs 1).1 ↔ ZFSet.pair w (xs 0).1 ∈ fracLtSet.{u} :=
  have hfcM := fracCodeSet_mem hM.isRudimentaryClosed
  have hltM := fracLtSet_mem hM
  (lzfConst hfcM).ball hM.isTransitiveClass
    (((lzfVar 0).mem (lzfVar 2)).iff (((lzfVar 0).pair hM (lzfVar 1)).mem (lzfConst hltM)))

private lemma natAdd1Mul_isDef (hM : M.IsZFModel) {m : ℕ} (hmM : natZF.{u} m ∈ M) :
    ZFClass.IsDef M 2 fun xs ↦ ∃ n₁ ∈ ZFSet.omega,
      ZFSet.pair (ZFSet.pair (xs 1).1 (natZF 1)) n₁ ∈ natAddSet ∧
      ZFSet.pair (ZFSet.pair (natZF m) n₁) (xs 0).1 ∈ natMulSet := by
  have htr := hM.isTransitiveClass; have hωM := hM.isRudimentaryClosed.omega_mem
  have h1M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨1, rfl⟩)
  exact (lzfConst hωM).bex htr <|
    ((((lzfVar 2).pair hM (lzfConst h1M)).pair hM (lzfVar 0)).mem (lzfConst (natAddSet_mem hM))).and
      ((((lzfConst hmM).pair hM (lzfVar 0)).pair hM (lzfVar 1)).mem (lzfConst (natMulSet_mem hM)))

private lemma triDenAt_isDef (hM : M.IsZFModel) {m : ℕ} (hmM : natZF.{u} m ∈ M) :
    ZFClass.IsDef M 2 fun xs ↦
      ∃ n₂ ∈ ZFSet.omega, ∃ t ∈ ZFSet.omega,
        ZFSet.pair (ZFSet.pair (xs 1).1 (natZF 2)) n₂ ∈ natAddSet ∧
        (∃ n₁ ∈ ZFSet.omega,
          ZFSet.pair (ZFSet.pair (xs 1).1 (natZF 1)) n₁ ∈ natAddSet ∧
          ZFSet.pair (ZFSet.pair (natZF m) n₁) t ∈ natMulSet) ∧
        ZFSet.pair (ZFSet.pair t n₂) (xs 0).1 ∈ natMulSet := by
  have htr := hM.isTransitiveClass; have hωM := hM.isRudimentaryClosed.omega_mem
  have h2M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨2, rfl⟩)
  refine (lzfConst hωM).bex htr <| (lzfConst hωM).bex htr ?_
  exact ((((lzfVar 3).pair hM (lzfConst h2M)).pair hM (lzfVar 1)).mem
      (lzfConst (natAddSet_mem hM))).and <|
    ((natAdd1Mul_isDef hM hmM).relabel ![0, 3]).and
      ((((lzfVar 0).pair hM (lzfVar 1)).pair hM (lzfVar 2)).mem (lzfConst (natMulSet_mem hM)))

private lemma triDenSeq_exists (hM : M.IsZFModel) (m : ℕ) :
    ∃ seqDen ∈ M, ZFSet.IsFunc ZFSet.omega ZFSet.omega seqDen ∧
      ∀ n : ℕ, ZFSet.pair (natZF n) (natZF (m * (n + 1) * (n + 2))) ∈ seqDen := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem
  have hmM : natZF.{u} m ∈ M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨m, rfl⟩)
  let seqDen : ZFSet.{u} := (ZFSet.omega.prod ZFSet.omega).sep fun nd ↦
    ∃ n ∈ ZFSet.omega, ∃ den ∈ ZFSet.omega,
      nd = ZFSet.pair n den ∧
      ∃ n₂ ∈ ZFSet.omega, ∃ t ∈ ZFSet.omega,
        ZFSet.pair (ZFSet.pair n (natZF 2)) n₂ ∈ natAddSet ∧
        (∃ n₁ ∈ ZFSet.omega,
          ZFSet.pair (ZFSet.pair n (natZF 1)) n₁ ∈ natAddSet ∧
          ZFSet.pair (ZFSet.pair (natZF m) n₁) t ∈ natMulSet) ∧
        ZFSet.pair (ZFSet.pair t n₂) den ∈ natMulSet
  have hseqDenM : seqDen ∈ M := lzfSep_mem hM (hrud.prod_mem hωM hωM) <|
    (lzfConst hωM).bex htr <| (lzfConst hωM).bex htr <|
      ((lzfVar 2).eq ((lzfVar 1).pair hM (lzfVar 0))).and
        ((triDenAt_isDef hM hmM).relabel ![0, 1])
  have hω : ∀ k : ℕ, natZF.{u} k ∈ ZFSet.omega := fun k ↦ mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩
  have hmk : ∀ n : ℕ, ZFSet.pair (natZF n) (natZF (m * (n + 1) * (n + 2))) ∈ seqDen :=
    fun n ↦ ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hω n, hω _⟩,
      natZF n, hω n, natZF (m * (n + 1) * (n + 2)), hω _, rfl,
      natZF (n + 2), hω _, natZF (m * (n + 1)), hω _, pair_mem_natAddSet_iff.mpr rfl,
      ⟨natZF (n + 1), hω _, pair_mem_natAddSet_iff.mpr rfl, pair_mem_natMulSet_iff.mpr rfl⟩,
      pair_mem_natMulSet_iff.mpr rfl⟩
  have hfunc : ZFSet.IsFunc ZFSet.omega ZFSet.omega seqDen := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    refine ⟨natZF (m * (n + 1) * (n + 2)), hmk n, fun y hy ↦ ?_⟩
    obtain ⟨_, xn, hxn, xden, hxden, hEq, xn₂, hxn₂, xt, hxt, h2, ⟨xn₁, hxn₁, h1, ht⟩, hden⟩ :=
      ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨n', rfl⟩ := mem_omega_iff_exists_natZF.mp hxn
    obtain rfl := natZF_injective hnEq
    obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxn₁
    obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxn₂
    obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxt
    obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxden
    obtain rfl := pair_mem_natAddSet_iff.mp h1
    obtain rfl := pair_mem_natAddSet_iff.mp h2
    obtain rfl := pair_mem_natMulSet_iff.mp ht
    obtain rfl := pair_mem_natMulSet_iff.mp hden
    rfl
  exact ⟨seqDen, hseqDenM, hfunc, hmk⟩

private lemma invTriSeq_exists (hM : M.IsZFModel) (num0 num1 m : ℕ) (hm : m ≠ 0) :
    ∃ seq ∈ M, ZFSet.IsFunc ZFSet.omega (realsZF M) seq ∧
      ∀ n : ℕ, ZFSet.pair (natZF n)
        (realToZFSet (((num0 : ℝ) - num1) / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ))))) ∈ seq := by
  classical
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have h0M : natZF.{u} num0 ∈ M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨num0, rfl⟩)
  have h1M : natZF.{u} num1 ∈ M := htr.mem_of_mem hωM (mem_omega_iff_exists_natZF.mpr ⟨num1, rfl⟩)
  obtain ⟨seqDen, hseqDenM, hseqDenFunc, hseqDenMem⟩ := triDenSeq_exists hM m
  let val : ℕ → ℝ := fun n ↦ ((num0 : ℝ) - num1) / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ)))
  have hval_mem : ∀ n : ℕ, realToZFSet.{u} (val n) ∈ M := fun n ↦ by
    have hEq : val n = ((((num0 : ℚ) - num1) / ((m * (n + 1) * (n + 2) : ℕ) : ℚ) : ℚ) : ℝ) := by
      simp [val, Nat.cast_mul]
    rw [hEq]; exact realToZFSet_ratCast_mem hM _
  let seq : ZFSet.{u} := (ZFSet.omega.prod (realsZF M)).sep fun nQ ↦
    ∃ n ∈ ZFSet.omega, ∃ Q ∈ realsZF M, ∃ den ∈ ZFSet.omega,
      nQ = ZFSet.pair n Q ∧ ZFSet.pair n den ∈ seqDen ∧
      (∀ w ∈ fracCodeSet, w ∈ Q ↔
        ZFSet.pair w (ZFSet.pair (ZFSet.pair (natZF num0) (natZF num1)) den) ∈ fracLtSet)
  have hseqM : seq ∈ M := by
    refine lzfSep_mem hM (hrud.prod_mem hωM hrM) ?_
    refine (lzfConst hωM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hωM).bex htr ?_
    let qCode := ((lzfConst h0M).pair hM (lzfConst h1M)).pair hM (lzfVar (k := 4) 0)
    have hcut : ZFClass.IsDef M 4 fun xs ↦ ∀ w ∈ fracCodeSet.{u}, w ∈ (xs 1).1 ↔
        ZFSet.pair w (ZFSet.pair (ZFSet.pair (natZF num0) (natZF num1)) (xs 0).1) ∈ fracLtSet :=
      (ZFClass.IsDef.ex (qCode.2.and ((cutOfCodeSet_isDef hM).relabel ![0, 2]))).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, qCode.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2⟩
    exact ((lzfVar 3).eq ((lzfVar 2).pair hM (lzfVar 1))).and <|
      (((lzfVar 2).pair hM (lzfVar 0)).mem (lzfConst hseqDenM)).and hcut
  have hQ_char : ∀ {n : ℕ} {Q : ZFSet.{u}}, Q ∈ realsZF M →
      (∀ w ∈ fracCodeSet, w ∈ Q ↔
        ZFSet.pair w (ZFSet.pair (ZFSet.pair (natZF num0) (natZF num1))
          (natZF (m * (n + 1) * (n + 2)))) ∈ fracLtSet) →
      Q = realToZFSet (val n) := fun {n} {Q} hQR hiff ↦ by
    obtain ⟨_, x, hQx⟩ := mem_realsZF_iff_exists_real.mp hQR
    have hden_nz : m * (n + 1) * (n + 2) ≠ 0 := mul_ne_zero (mul_ne_zero hm (by omega)) (by omega)
    have hval : (decodeFrac (ZFSet.pair (ZFSet.pair (natZF.{u} num0) (natZF num1))
        (natZF (m * (n + 1) * (n + 2)))) : ℝ) = val n := by
      rw [decodeFrac_mk num0 num1 hden_nz]; simp only [val]; push_cast; ring
    have hQx_eq : x = val n := by
      apply le_antisymm
      · by_contra! hgt
        obtain ⟨q, _, hq2⟩ := exists_rat_btwn hgt
        have hmem := (hiff (encodeRat q) (encodeRat_mem_fracCodeSet q)).mp
          (hQx ▸ mem_realToZFSet_iff.mpr
            ⟨encodeRat_mem_fracCodeSet q, by simpa [decodeFrac_encodeRat] using hq2⟩)
        have hltq := (pair_mem_fracLtSet_iff.mp hmem).2.2
        rw [decodeFrac_encodeRat] at hltq
        have hltR : (q : ℝ) < val n := hval ▸ Rat.cast_lt.mpr hltq
        linarith
      · by_contra! hlt
        obtain ⟨q, _, hq2⟩ := exists_rat_btwn hlt
        have hcodeM : ZFSet.pair (ZFSet.pair (natZF.{u} num0) (natZF num1))
            (natZF (m * (n + 1) * (n + 2))) ∈ fracCodeSet :=
          mem_fracCodeSet_iff.mpr ⟨num0, num1, _, hden_nz, rfl⟩
        have hltq : decodeFrac (encodeRat.{u} q) <
            decodeFrac (ZFSet.pair (ZFSet.pair (natZF.{u} num0) (natZF num1))
              (natZF (m * (n + 1) * (n + 2)))) := by
          rw [decodeFrac_encodeRat, ← Rat.cast_lt (K := ℝ), hval]; exact hq2
        have hmem := (hiff (encodeRat q) (encodeRat_mem_fracCodeSet q)).mpr
          (pair_mem_fracLtSet_iff.mpr ⟨encodeRat_mem_fracCodeSet q, hcodeM, hltq⟩)
        rw [hQx, mem_realToZFSet_iff, decodeFrac_encodeRat] at hmem
        linarith
    exact hQx.trans (congrArg realToZFSet hQx_eq)
  have hω : ∀ k : ℕ, natZF.{u} k ∈ ZFSet.omega := fun k ↦ mem_omega_iff_exists_natZF.mpr ⟨k, rfl⟩
  have hmk : ∀ n : ℕ, ZFSet.pair (natZF n) (realToZFSet (val n)) ∈ seq := fun n ↦ by
    let Q := realToZFSet.{u} (val n)
    have hQM : Q ∈ M := hval_mem n
    have hQR := realToZFSet_mem_realsZF_iff.mpr hQM
    have hden_nz : m * (n + 1) * (n + 2) ≠ 0 := mul_ne_zero (mul_ne_zero hm (by omega)) (by omega)
    have hcodeM : ZFSet.pair (ZFSet.pair (natZF.{u} num0) (natZF num1))
        (natZF (m * (n + 1) * (n + 2))) ∈ fracCodeSet :=
      mem_fracCodeSet_iff.mpr ⟨num0, num1, _, hden_nz, rfl⟩
    have hvalR : (decodeFrac (ZFSet.pair (ZFSet.pair (natZF.{u} num0) (natZF num1))
        (natZF (m * (n + 1) * (n + 2)))) : ℝ) = val n := by
      rw [decodeFrac_mk num0 num1 hden_nz]; simp only [val]; push_cast; ring
    have hQiff : ∀ w ∈ fracCodeSet, w ∈ Q ↔
        ZFSet.pair w (ZFSet.pair (ZFSet.pair (natZF num0) (natZF num1))
          (natZF (m * (n + 1) * (n + 2)))) ∈ fracLtSet := fun w hw ↦ by
      rw [mem_realToZFSet_iff, pair_mem_fracLtSet_iff, ← Rat.cast_lt (K := ℝ), hvalR]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hw, hcodeM, h⟩, fun ⟨_, _, h⟩ ↦ ⟨hw, h⟩⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hω n, hQR⟩,
      natZF n, hω n, Q, hQR, natZF (m * (n + 1) * (n + 2)), hω _, rfl,
      hseqDenMem n, hQiff⟩
  have hfunc : ZFSet.IsFunc ZFSet.omega (realsZF M) seq := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    refine ⟨realToZFSet (val n), hmk n, fun y hy ↦ ?_⟩
    obtain ⟨_, xn, hxn, Q₁, hQ₁R, xden, _, hEq, hden, hQ₁iff⟩ := ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨n', rfl⟩ := mem_omega_iff_exists_natZF.mp hxn
    obtain rfl := natZF_injective hnEq
    have hdenEq : xden = natZF (m * (n + 1) * (n + 2)) :=
      (hseqDenFunc.2 (natZF n) hx).unique hden (hseqDenMem n)
    subst hdenEq
    exact hQ_char hQ₁R hQ₁iff
  exact ⟨seq, hseqM, hfunc, hmk⟩

private lemma splitMidSeq_exists (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) {a b : ℝ} (ha : realToZFSet.{u} a ∈ M)
    (hb : realToZFSet.{u} b ∈ M) :
    ∃ gMid : ZFSet.{u}, IsZFIntervalSeq M gMid ∧
      ∀ n : ℕ, zfIntervalEndpoints M gMid n =
        (max (zfIntervalEndpoints M f n).1 a, min (zfIntervalEndpoints M f n).2 b) := by
  classical
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have haR := realToZFSet_mem_realsZF_iff.mpr ha
  have hbR := realToZFSet_mem_realsZF_iff.mpr hb
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  let aCut := realToZFSet.{u} a; let bCut := realToZFSet.{u} b
  let gMid : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ n ∈ ZFSet.omega, ∃ c ∈ realsZF M, ∃ d ∈ realsZF M,
      ∃ c' ∈ realsZF M, ∃ d' ∈ realsZF M,
        np = ZFSet.pair n (ZFSet.pair c' d') ∧ ZFSet.pair n (ZFSet.pair c d) ∈ f ∧
        ((c ⊆ aCut ∧ c' = aCut) ∨ (¬ c ⊆ aCut ∧ c' = c)) ∧
        ((d ⊆ bCut ∧ d' = d) ∨ (¬ d ⊆ bCut ∧ d' = bCut))
  have hgMidM : gMid ∈ M := lzfSep_mem hM hdomM <|
    (lzfConst hωM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
      (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
        ((lzfVar 5).eq ((lzfVar 4).pair hM ((lzfVar 1).pair hM (lzfVar 0)))).and <|
        (((lzfVar 4).pair hM ((lzfVar 3).pair hM (lzfVar 2))).mem (lzfConst hf.1)).and <|
        ((((lzfVar 3).sub hM (lzfConst ha)).and ((lzfVar 1).eq (lzfConst ha))).or
          ((((lzfVar 3).sub hM (lzfConst ha)).not).and ((lzfVar 1).eq (lzfVar 3)))).and
        ((((lzfVar 2).sub hM (lzfConst hb)).and ((lzfVar 0).eq (lzfVar 2))).or
          ((((lzfVar 2).sub hM (lzfConst hb)).not).and ((lzfVar 0).eq (lzfConst hb))))
  have hgMidFunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) gMid := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    obtain ⟨c, hcR, d, hdR, hmem, _⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
    let c' := if c ⊆ aCut then aCut else c
    let d' := if d ⊆ bCut then d else bCut
    have hc'R : c' ∈ realsZF M := by dsimp [c']; split_ifs <;> assumption
    have hd'R : d' ∈ realsZF M := by dsimp [d']; split_ifs <;> assumption
    refine ⟨ZFSet.pair c' d', ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hx, ZFSet.pair_mem_prod.mpr ⟨hc'R, hd'R⟩⟩,
      natZF n, hx, c, hcR, d, hdR, c', hc'R, d', hd'R, rfl, hmem,
      by by_cases h : c ⊆ aCut <;> simp [c', h],
      by by_cases h : d ⊆ bCut <;> simp [d', h]⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, _, _, c₁, _, d₁, _, c₁', _, d₁', _, hEq, hmem₁, hc₁, hd₁⟩ := ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    have hpeq := (hf.2.2 (natZF n) hx).unique (hnEq ▸ hmem₁) hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
    have hcEq : c₁' = c' := by rcases hc₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [c', h]
    have hdEq : d₁' = d' := by rcases hd₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [d', h]
    rw [hcEq, hdEq]
  have hgMid : IsZFIntervalSeq M gMid := ⟨hgMidM, hgMidFunc⟩
  refine ⟨gMid, hgMid, fun n ↦ ?_⟩
  obtain ⟨c, hcR, d, hdR, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
  let c' := if c ⊆ aCut then aCut else c
  let d' := if d ⊆ bCut then d else bCut
  have hc'R : c' ∈ realsZF M := by dsimp [c']; split_ifs <;> assumption
  have hd'R : d' ∈ realsZF M := by dsimp [d']; split_ifs <;> assumption
  have hmem' : ZFSet.pair (natZF n) (ZFSet.pair c' d') ∈ gMid := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
      ZFSet.pair_mem_prod.mpr ⟨hc'R, hd'R⟩⟩,
      natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩, c, hcR, d, hdR, c', hc'R, d', hd'R, rfl,
      hmem, by by_cases h : c ⊆ aCut <;> simp [c', h],
      by by_cases h : d ⊆ bCut <;> simp [d', h]⟩
  rw [zfIntervalEndpoints_eq hgMid hc'R hd'R hmem', hEq]
  have hc_le : zfToReal M c ≤ a ↔ c ⊆ aCut := by
    rw [← zfToReal_le_iff hcR haR, zfToReal_realToZFSet ha]
  have hd_le : zfToReal M d ≤ b ↔ d ⊆ bCut := by
    rw [← zfToReal_le_iff hdR hbR, zfToReal_realToZFSet hb]
  have hc'v : zfToReal M c' = max (zfToReal M c) a := by
    by_cases h : c ⊆ aCut
    · simp [c', h, aCut, zfToReal_realToZFSet ha, max_eq_right (hc_le.mpr h)]
    · simp [c', h, max_eq_left (not_le.mp (fun hl ↦ h (hc_le.mp hl))).le]
  have hd'v : zfToReal M d' = min (zfToReal M d) b := by
    by_cases h : d ⊆ bCut
    · simp [d', h, min_eq_left (hd_le.mpr h)]
    · simp [d', h, bCut, zfToReal_realToZFSet hb,
        min_eq_right (not_le.mp (fun hl ↦ h (hd_le.mp hl))).le]
  rw [hc'v, hd'v]

private lemma splitLeftSeq_exists (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) {a : ℝ} (ha : realToZFSet.{u} a ∈ M)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ gL : ZFSet.{u}, IsZFIntervalSeq M gL ∧
      ∀ n : ℕ, zfIntervalEndpoints M gL n =
        ((zfIntervalEndpoints M f n).1,
          min (zfIntervalEndpoints M f n).2
            (a + 1 / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ))))) := by
  classical
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have hraddM := realAddSet_mem hM
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  obtain ⟨seq, hseqM, hseqFunc, hseqMem⟩ := invTriSeq_exists hM 1 0 m hm
  let δn : ℕ → ℝ := fun n ↦ 1 / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ)))
  have hδ_eq : ∀ n : ℕ,
      (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ))) = δn n := by
    intro n; simp [δn]
  have hseqMem' : ∀ n : ℕ, ZFSet.pair (natZF n) (realToZFSet.{u} (δn n)) ∈ seq := fun n ↦ by
    rw [← hδ_eq n]; exact hseqMem n
  let aCut := realToZFSet.{u} a
  let gL : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ n ∈ ZFSet.omega, ∃ c ∈ realsZF M, ∃ d ∈ realsZF M,
      ∃ Q ∈ realsZF M, ∃ ap ∈ realsZF M, ∃ d' ∈ realsZF M,
        np = ZFSet.pair n (ZFSet.pair c d') ∧ ZFSet.pair n (ZFSet.pair c d) ∈ f ∧
        ZFSet.pair n Q ∈ seq ∧ ZFSet.pair (ZFSet.pair aCut Q) ap ∈ realAddSet M ∧
        ((d ⊆ ap ∧ d' = d) ∨ (¬ d ⊆ ap ∧ d' = ap))
  have hgLM : gL ∈ M := lzfSep_mem hM hdomM <|
    (lzfConst hωM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
      (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
        ((lzfVar 6).eq ((lzfVar 5).pair hM ((lzfVar 4).pair hM (lzfVar 0)))).and <|
        (((lzfVar 5).pair hM ((lzfVar 4).pair hM (lzfVar 3))).mem (lzfConst hf.1)).and <|
        (((lzfVar 5).pair hM (lzfVar 2)).mem (lzfConst hseqM)).and <|
        ((((lzfConst ha).pair hM (lzfVar 2)).pair hM (lzfVar 1)).mem (lzfConst hraddM)).and <|
        ((((lzfVar 3).sub hM (lzfVar 1)).and ((lzfVar 0).eq (lzfVar 3))).or
          ((((lzfVar 3).sub hM (lzfVar 1)).not).and ((lzfVar 0).eq (lzfVar 1))))
  have hδ_mem : ∀ n : ℕ, realToZFSet.{u} (δn n) ∈ M := fun n ↦
    (mem_realsZF_iff.mp ((ZFSet.pair_mem_prod.mp (hseqFunc.1 (hseqMem' n))).2)).1
  have hgLFunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) gL := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    obtain ⟨c, hcR, d, hdR, hmem, _⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
    let Q := realToZFSet.{u} (δn n)
    have hQM : Q ∈ M := hδ_mem n
    have hQR := realToZFSet_mem_realsZF_iff.mpr hQM
    let ap := realToZFSet.{u} (a + δn n)
    have hapM := realToZFSet_add_mem hM ha hQM
    have hapR := realToZFSet_mem_realsZF_iff.mpr hapM
    let d' := if d ⊆ ap then d else ap
    have hd'R : d' ∈ realsZF M := by dsimp [d']; split_ifs <;> assumption
    refine ⟨ZFSet.pair c d', ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hx, ZFSet.pair_mem_prod.mpr ⟨hcR, hd'R⟩⟩,
      natZF n, hx, c, hcR, d, hdR, Q, hQR, ap, hapR, d', hd'R, rfl, hmem,
      hseqMem' n, (pair_mem_realAddSet_iff ha hQM hapM).mpr rfl,
      by by_cases h : d ⊆ ap <;> simp [d', h]⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, xn, _, c₁, _, d₁, _, Q₁, _, ap₁, hap₁R, d₁', _, hEq, hmem₁, hq₁, hadd, hd₁⟩ :=
      ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    have hpeq := (hf.2.2 (natZF n) hx).unique (hnEq ▸ hmem₁) hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
    have hQ₁Eq : Q₁ = Q := (hseqFunc.2 (natZF n) hx).unique (hnEq ▸ hq₁) (hseqMem' n)
    subst hQ₁Eq
    have hap₁Eq : ap₁ = ap := by
      have := (pair_mem_realAddSet_iff ha hQM (zfToReal_mem_M hap₁R)).mp
      rw [realToZFSet_zfToReal hap₁R] at this
      rw [← realToZFSet_zfToReal hap₁R, ← this hadd]
    subst hap₁Eq
    have hd₁Eq : d₁' = d' := by rcases hd₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [d', h]
    rw [hd₁Eq]
  have hgL : IsZFIntervalSeq M gL := ⟨hgLM, hgLFunc⟩
  refine ⟨gL, hgL, fun n ↦ ?_⟩
  obtain ⟨c, hcR, d, hdR, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
  let Q := realToZFSet.{u} (δn n); have hQM := hδ_mem n
  have hQR := realToZFSet_mem_realsZF_iff.mpr hQM
  let ap := realToZFSet.{u} (a + δn n); have hapM := realToZFSet_add_mem hM ha hQM
  have hapR := realToZFSet_mem_realsZF_iff.mpr hapM
  let d' := if d ⊆ ap then d else ap
  have hd'R : d' ∈ realsZF M := by dsimp [d']; split_ifs <;> assumption
  have hmem' : ZFSet.pair (natZF n) (ZFSet.pair c d') ∈ gL := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
      ZFSet.pair_mem_prod.mpr ⟨hcR, hd'R⟩⟩,
      natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩, c, hcR, d, hdR, Q, hQR, ap, hapR,
      d', hd'R, rfl, hmem, hseqMem' n, (pair_mem_realAddSet_iff ha hQM hapM).mpr rfl,
      by by_cases h : d ⊆ ap <;> simp [d', h]⟩
  rw [zfIntervalEndpoints_eq hgL hcR hd'R hmem', hEq]
  have hd_le : zfToReal M d ≤ a + δn n ↔ d ⊆ ap := by
    rw [← zfToReal_le_iff hdR hapR, zfToReal_realToZFSet hapM]
  have hd'v : zfToReal M d' = min (zfToReal M d) (a + δn n) := by
    by_cases h : d ⊆ ap
    · simp [d', h, min_eq_left (hd_le.mpr h)]
    · simp [d', h, ap, zfToReal_realToZFSet hapM,
        min_eq_right (not_le.mp (fun hl ↦ h (hd_le.mp hl))).le]
  rw [hd'v]

private lemma splitRightSeq_exists (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) {b : ℝ} (hb : realToZFSet.{u} b ∈ M)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ gR : ZFSet.{u}, IsZFIntervalSeq M gR ∧
      ∀ n : ℕ, zfIntervalEndpoints M gR n =
        (max (zfIntervalEndpoints M f n).1
          (b - 1 / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ)))),
          (zfIntervalEndpoints M f n).2) := by
  classical
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have hrM := realsZF_mem hM
  have hraddM := realAddSet_mem hM
  have hdomM := hrud.prod_mem hωM (hrud.prod_mem hrM hrM)
  obtain ⟨seq, hseqM, hseqFunc, hseqMem⟩ := invTriSeq_exists hM 0 1 m hm
  let δn : ℕ → ℝ := fun n ↦ 1 / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ)))
  have hδ_eq : ∀ n : ℕ,
      (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ))) = -δn n := by
    intro n; simp only [Nat.cast_zero, Nat.cast_one, δn]; ring
  have hseqMem' : ∀ n : ℕ, ZFSet.pair (natZF n) (realToZFSet.{u} (-δn n)) ∈ seq := fun n ↦ by
    rw [← hδ_eq n]; exact hseqMem n
  let bCut := realToZFSet.{u} b
  let gR : ZFSet.{u} := (ZFSet.omega.prod ((realsZF M).prod (realsZF M))).sep fun np ↦
    ∃ n ∈ ZFSet.omega, ∃ c ∈ realsZF M, ∃ d ∈ realsZF M,
      ∃ Q ∈ realsZF M, ∃ bm ∈ realsZF M, ∃ c' ∈ realsZF M,
        np = ZFSet.pair n (ZFSet.pair c' d) ∧ ZFSet.pair n (ZFSet.pair c d) ∈ f ∧
        ZFSet.pair n Q ∈ seq ∧ ZFSet.pair (ZFSet.pair bCut Q) bm ∈ realAddSet M ∧
        ((c ⊆ bm ∧ c' = bm) ∨ (¬ c ⊆ bm ∧ c' = c))
  have hgRM : gR ∈ M := lzfSep_mem hM hdomM <|
    (lzfConst hωM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
      (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <| (lzfConst hrM).bex htr <|
        ((lzfVar 6).eq ((lzfVar 5).pair hM ((lzfVar 0).pair hM (lzfVar 3)))).and <|
        (((lzfVar 5).pair hM ((lzfVar 4).pair hM (lzfVar 3))).mem (lzfConst hf.1)).and <|
        (((lzfVar 5).pair hM (lzfVar 2)).mem (lzfConst hseqM)).and <|
        ((((lzfConst hb).pair hM (lzfVar 2)).pair hM (lzfVar 1)).mem (lzfConst hraddM)).and <|
        ((((lzfVar 4).sub hM (lzfVar 1)).and ((lzfVar 0).eq (lzfVar 1))).or
          ((((lzfVar 4).sub hM (lzfVar 1)).not).and ((lzfVar 0).eq (lzfVar 4))))
  have hδ_mem : ∀ n : ℕ, realToZFSet.{u} (-δn n) ∈ M := fun n ↦
    (mem_realsZF_iff.mp ((ZFSet.pair_mem_prod.mp (hseqFunc.1 (hseqMem' n))).2)).1
  have hgRFunc : ZFSet.IsFunc ZFSet.omega ((realsZF M).prod (realsZF M)) gR := by
    refine ⟨fun _ hx ↦ (ZFSet.mem_sep.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    obtain ⟨c, hcR, d, hdR, hmem, _⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
    let Q := realToZFSet.{u} (-δn n); have hQM := hδ_mem n
    have hQR := realToZFSet_mem_realsZF_iff.mpr hQM
    let bm := realToZFSet.{u} (b - δn n)
    have hbmM : bm ∈ M := by
      have hbadd : b - δn n = b + -δn n := by ring
      dsimp [bm]; rw [hbadd]; exact realToZFSet_add_mem hM hb hQM
    have hbmR := realToZFSet_mem_realsZF_iff.mpr hbmM
    let c' := if c ⊆ bm then bm else c
    have hc'R : c' ∈ realsZF M := by dsimp [c']; split_ifs <;> assumption
    refine ⟨ZFSet.pair c' d, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hx, ZFSet.pair_mem_prod.mpr ⟨hc'R, hdR⟩⟩,
      natZF n, hx, c, hcR, d, hdR, Q, hQR, bm, hbmR, c', hc'R, rfl, hmem,
      hseqMem' n, (pair_mem_realAddSet_iff hb hQM hbmM).mpr (by ring),
      by by_cases h : c ⊆ bm <;> simp [c', h]⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, xn, _, c₁, _, d₁, _, Q₁, _, bm₁, hbm₁R, c₁', _, hEq, hmem₁, hq₁, hadd, hc₁⟩ :=
      ZFSet.mem_sep.mp hy
    obtain ⟨hnEq, rfl⟩ := ZFSet.pair_injective hEq
    have hpeq := (hf.2.2 (natZF n) hx).unique (hnEq ▸ hmem₁) hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
    have hQ₁Eq : Q₁ = Q := (hseqFunc.2 (natZF n) hx).unique (hnEq ▸ hq₁) (hseqMem' n)
    subst hQ₁Eq
    have hbm₁Eq : bm₁ = bm := by
      have := (pair_mem_realAddSet_iff hb hQM (zfToReal_mem_M hbm₁R)).mp
      rw [realToZFSet_zfToReal hbm₁R] at this
      have hbsub : b + -δn n = b - δn n := by ring
      rw [← realToZFSet_zfToReal hbm₁R, ← this hadd, hbsub]
    subst hbm₁Eq
    have hc₁Eq : c₁' = c' := by rcases hc₁ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [c', h]
    rw [hc₁Eq]
  have hgR : IsZFIntervalSeq M gR := ⟨hgRM, hgRFunc⟩
  refine ⟨gR, hgR, fun n ↦ ?_⟩
  obtain ⟨c, hcR, d, hdR, hmem, hEq⟩ := exists_pair_mem_of_isZFIntervalSeq hf n
  let Q := realToZFSet.{u} (-δn n); have hQM := hδ_mem n
  have hQR := realToZFSet_mem_realsZF_iff.mpr hQM
  let bm := realToZFSet.{u} (b - δn n)
  have hbmM : bm ∈ M := by
    have hbadd : b - δn n = b + -δn n := by ring
    dsimp [bm]; rw [hbadd]; exact realToZFSet_add_mem hM hb hQM
  have hbmR := realToZFSet_mem_realsZF_iff.mpr hbmM
  let c' := if c ⊆ bm then bm else c
  have hc'R : c' ∈ realsZF M := by dsimp [c']; split_ifs <;> assumption
  have hmem' : ZFSet.pair (natZF n) (ZFSet.pair c' d) ∈ gR := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩,
      ZFSet.pair_mem_prod.mpr ⟨hc'R, hdR⟩⟩,
      natZF n, mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩, c, hcR, d, hdR, Q, hQR, bm, hbmR,
      c', hc'R, rfl, hmem, hseqMem' n, (pair_mem_realAddSet_iff hb hQM hbmM).mpr (by ring),
      by by_cases h : c ⊆ bm <;> simp [c', h]⟩
  rw [zfIntervalEndpoints_eq hgR hc'R hdR hmem', hEq]
  have hc_le : zfToReal M c ≤ b - δn n ↔ c ⊆ bm := by
    rw [← zfToReal_le_iff hcR hbmR, zfToReal_realToZFSet hbmM]
  have hc'v : zfToReal M c' = max (zfToReal M c) (b - δn n) := by
    by_cases h : c ⊆ bm
    · simp [c', h, bm, zfToReal_realToZFSet hbmM, max_eq_right (hc_le.mpr h)]
    · simp [c', h, max_eq_left (not_le.mp (fun hl ↦ h (hc_le.mp hl))).le]
  rw [hc'v]

private lemma splitIntervalSeq_exists (hM : M.IsZFModel) {f : ZFSet.{u}}
    (hf : IsZFIntervalSeq M f) {a b : ℝ} (hab : a ≤ b)
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) {m : ℕ} (hm : m ≠ 0) :
    ∃ gMid gSide : ZFSet.{u},
      IsZFIntervalSeq M gMid ∧ IsZFIntervalSeq M gSide ∧
      zfIntervalSeqLength M gMid + zfIntervalSeqLength M gSide ≤
        zfIntervalSeqLength M f + ENNReal.ofReal (2 / (m : ℝ)) ∧
      (∀ u ∈ zfOpenInterval M a b,
        (∃ n : ℕ, (zfIntervalEndpoints M f n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M f n).2) →
        ∃ n : ℕ, (zfIntervalEndpoints M gMid n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M gMid n).2) ∧
      (∀ u ∈ realsZF M, u ∉ zfOpenInterval M a b →
        (∃ n : ℕ, (zfIntervalEndpoints M f n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M f n).2) →
        ∃ n : ℕ, (zfIntervalEndpoints M gSide n).1 < zfToReal M u ∧
          zfToReal M u < (zfIntervalEndpoints M gSide n).2) := by
  let δn : ℕ → ℝ := fun n ↦ 1 / ((m : ℝ) * ((n + 1 : ℝ)) * ((n + 2 : ℝ)))
  obtain ⟨gMid, hgMid, hgMidEnd⟩ := splitMidSeq_exists hM hf ha hb
  obtain ⟨gL, hgL, hgLEnd⟩ := splitLeftSeq_exists hM hf ha hm
  obtain ⟨gR, hgR, hgREnd⟩ := splitRightSeq_exists hM hf hb hm
  obtain ⟨gSide, hgSide, hgSideLen, hgSideEnd⟩ := interleaveSeq_exists hM hgL hgR
  refine ⟨gMid, gSide, hgMid, hgSide, ?_, ?_, ?_⟩
  · rw [hgSideLen, ← add_assoc, zfIntervalSeqLength, zfIntervalSeqLength, zfIntervalSeqLength]
    have hsum1 : (∑' n : ℕ, zfIntervalTermLen M gMid n) +
        (∑' n : ℕ, zfIntervalTermLen M gL n) + (∑' n : ℕ, zfIntervalTermLen M gR n) =
        ∑' n : ℕ, (zfIntervalTermLen M gMid n +
          zfIntervalTermLen M gL n + zfIntervalTermLen M gR n) := by
      simp_rw [tsum_add]
    rw [hsum1]
    have hbound : ∀ n : ℕ,
        zfIntervalTermLen M gMid n + zfIntervalTermLen M gL n + zfIntervalTermLen M gR n ≤
          zfIntervalTermLen M f n + ENNReal.ofReal (2 * δn n) := fun n ↦ by
      simp only [zfIntervalTermLen, hgMidEnd n, hgLEnd n, hgREnd n]
      have hδpos : 0 ≤ δn n := by positivity
      have hreal := interval_split_real_bound
        (c := (zfIntervalEndpoints M f n).1) (d := (zfIntervalEndpoints M f n).2) hab hδpos
      have hof : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x ↦ by
        by_cases hx : 0 ≤ x
        · rw [max_eq_left hx]
        · have hx' := (not_le.mp hx).le
          rw [max_eq_right hx', ENNReal.ofReal_eq_zero.mpr hx', ENNReal.ofReal_zero]
      rw [hof (min _ _ - max _ _), hof (min _ _ - _), hof (_ - max _ _), hof (_ - _),
        ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
        ← ENNReal.ofReal_add (le_max_right _ _) (mul_nonneg (by norm_num) hδpos)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc (∑' n : ℕ, (zfIntervalTermLen M gMid n +
            zfIntervalTermLen M gL n + zfIntervalTermLen M gR n))
        ≤ ∑' n : ℕ, (zfIntervalTermLen M f n + ENNReal.ofReal (2 * δn n)) :=
          tsum_le_tsum hbound
      _ = zfIntervalSeqLength M f + ∑' n : ℕ, ENNReal.ofReal (2 * δn n) := by
          rw [tsum_add]; rfl
      _ ≤ zfIntervalSeqLength M f + ENNReal.ofReal (2 / (m : ℝ)) := by
          gcongr
          have hmul : ∀ n : ℕ, ENNReal.ofReal (2 * δn n) =
              ENNReal.ofReal (2 / (m : ℝ)) *
                ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (n + 2 : ℝ))) := fun n ↦ by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp [δn]; ring
          simp_rw [hmul, ENNReal.tsum_mul_left]
          calc ENNReal.ofReal (2 / (m : ℝ)) *
                ∑' n : ℕ, ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (n + 2 : ℝ)))
              ≤ ENNReal.ofReal (2 / (m : ℝ)) * 1 := by
                gcongr; exact tsum_telescope_inv_le_one
            _ = ENNReal.ofReal (2 / (m : ℝ)) := mul_one _
  · intro u hu ⟨n, haₙ, hbₙ⟩
    obtain ⟨_, hau, hub⟩ := mem_zfOpenInterval_iff.mp hu
    exact ⟨n, by rw [hgMidEnd n]; exact ⟨max_lt haₙ hau, lt_min hbₙ hub⟩⟩
  · intro u huR huNot ⟨n, haₙ, hbₙ⟩
    have hδpos : 0 < δn n := by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      positivity
    by_cases hua : zfToReal M u ≤ a
    · refine ⟨2 * n, ?_⟩
      rw [(hgSideEnd n).1, hgLEnd n]
      exact ⟨haₙ, lt_min hbₙ (by linarith)⟩
    · have hbu : b ≤ zfToReal M u := by
        by_contra! hlt
        exact huNot (ZFSet.mem_sep.mpr ⟨huR, lt_of_not_ge hua, hlt⟩)
      refine ⟨2 * n + 1, ?_⟩
      rw [(hgSideEnd n).2, hgREnd n]
      exact ⟨max_lt haₙ (by linarith), hbₙ⟩

theorem zfOpenInterval_isZFLebesgueMeasurable (hM : M.IsZFModel) {a b : ℝ}
    (ha : realToZFSet.{u} a ∈ M) (hb : realToZFSet.{u} b ∈ M) :
    IsZFLebesgueMeasurable M (zfOpenInterval M a b) := by
  refine ⟨zfOpenInterval_mem hM ha hb, zfOpenInterval_sub_realsZF, fun T hTM hTsub ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · have hEq : T = (T ∩ zfOpenInterval M a b) ∪ (T \ zfOpenInterval M a b) := by
      ext x; simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]; tauto
    conv_lhs => rw [hEq]
    exact zfLebesgueOuterMeasure_union_le hM _ _
  · by_cases hab : b ≤ a
    · have hempty : zfOpenInterval M a b = ∅ := by
        ext u; simp only [mem_zfOpenInterval_iff, ZFSet.notMem_empty, iff_false, not_and]
        intro _ ha' hb'; linarith
      have hTint : T ∩ zfOpenInterval M a b = ∅ := by ext x; simp [hempty]
      have hTsdiff : T \ zfOpenInterval M a b = T := by ext x; simp [hempty]
      rw [hTint, hTsdiff, zfLebesgueOuterMeasure_empty hM, zero_add]
    · have hab' : a ≤ b := (lt_of_not_ge hab).le
      by_cases hT : zfLebesgueOuterMeasure M T = ⊤
      · simp [hT]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
      have hδ : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
      have hltT : (⨅ f, ⨅ (_ : IsZFIntervalCover M T f), zfIntervalSeqLength M f) <
          zfLebesgueOuterMeasure M T + δ := ENNReal.lt_add_right hT hδ.ne'
      simp only [iInf_lt_iff] at hltT
      obtain ⟨f, hfcov, hflen⟩ := hltT
      obtain ⟨m, hmpos, hmle⟩ : ∃ m : ℕ, m ≠ 0 ∧ ENNReal.ofReal (2 / (m : ℝ)) ≤ δ := by
        have hδpos : 0 < δ.toReal ∨ δ = ⊤ := by
          rcases eq_or_ne δ ⊤ with htop | hne
          · exact Or.inr htop
          · exact Or.inl (ENNReal.toReal_pos hδ.ne' hne)
        rcases hδpos with hδr | htop
        · obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ.toReal)
          have hmpos : 0 < m := by
            have : 0 < 2 / δ.toReal := by positivity
            exact_mod_cast this.trans hm
          refine ⟨m, hmpos.ne', ?_⟩
          have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
          have h2m : 2 / (m : ℝ) ≤ δ.toReal := by
            rw [div_le_iff₀ hm0]
            have := (div_lt_iff₀ hδr).mp hm
            linarith
          exact (ENNReal.ofReal_le_ofReal h2m).trans ENNReal.ofReal_toReal_le
        · exact ⟨1, one_ne_zero, htop ▸ le_top⟩
      obtain ⟨gMid, gSide, hgMid, hgSide, hlen, hcovMid, hcovSide⟩ :=
        splitIntervalSeq_exists hM hfcov.2.1 hab' ha hb hmpos
      have hMidCov : IsZFIntervalCover M (T ∩ zfOpenInterval M a b) gMid :=
        ⟨fun _ hx ↦ hTsub (ZFSet.mem_inter.mp hx).1, hgMid, fun u hu ↦
          hcovMid u (ZFSet.mem_inter.mp hu).2 (hfcov.2.2 u (ZFSet.mem_inter.mp hu).1)⟩
      have hSideCov : IsZFIntervalCover M (T \ zfOpenInterval M a b) gSide :=
        ⟨fun _ hx ↦ hTsub (ZFSet.mem_sdiff.mp hx).1, hgSide, fun u hu ↦
          hcovSide u (hTsub (ZFSet.mem_sdiff.mp hu).1) (ZFSet.mem_sdiff.mp hu).2
            (hfcov.2.2 u (ZFSet.mem_sdiff.mp hu).1)⟩
      calc zfLebesgueOuterMeasure M (T ∩ zfOpenInterval M a b) +
              zfLebesgueOuterMeasure M (T \ zfOpenInterval M a b)
          ≤ zfIntervalSeqLength M gMid + zfIntervalSeqLength M gSide :=
              add_le_add (iInf₂_le gMid hMidCov) (iInf₂_le gSide hSideCov)
        _ ≤ zfIntervalSeqLength M f + ENNReal.ofReal (2 / (m : ℝ)) := hlen
        _ ≤ (zfLebesgueOuterMeasure M T + δ) + δ := add_le_add hflen.le hmle
        _ = zfLebesgueOuterMeasure M T + ε := by
            rw [add_assoc, ENNReal.add_halves]

theorem IsZFLebesgueMeasurable.inter {M : ZFClass.{u}} (hM : M.IsZFModel) {A B : ZFSet.{u}}
    (hA : IsZFLebesgueMeasurable M A) (hB : IsZFLebesgueMeasurable M B) :
    IsZFLebesgueMeasurable M (A ∩ B) := by
  let hrud := hM.isRudimentaryClosed
  refine ⟨hrud.inter_mem hA.1 hB.1, fun _ h ↦ hA.2.1 (ZFSet.mem_inter.mp h).1,
    fun T hTM hTsub ↦ ?_⟩
  have hTB : T ∩ B ∈ M := hrud.inter_mem hTM hB.1
  have hTAB : T \ (A ∩ B) = (T \ B) ∪ ((T ∩ B) \ A) := by
    ext x; simp only [ZFSet.mem_sdiff, ZFSet.mem_union, ZFSet.mem_inter]; tauto
  have hTBs : (T \ (A ∩ B)) ∩ B = (T ∩ B) \ A := by
    ext x; simp only [ZFSet.mem_sdiff, ZFSet.mem_inter]; tauto
  have hTBc : (T \ (A ∩ B)) \ B = T \ B := by
    ext x; simp only [ZFSet.mem_sdiff, ZFSet.mem_inter]; tauto
  have hT_AB : T ∩ (A ∩ B) = (T ∩ B) ∩ A := by
    ext x; simp only [ZFSet.mem_inter]; tauto
  have hdiffM : T \ (A ∩ B) ∈ M := hrud.sdiff_mem hTM (hrud.inter_mem hA.1 hB.1)
  have hdiffSub : T \ (A ∩ B) ⊆ realsZF M := fun _ h ↦ hTsub (ZFSet.mem_sdiff.mp h).1
  have h1 := hB.2.2 T hTM hTsub
  have h2 := hA.2.2 (T ∩ B) hTB (fun _ h ↦ hTsub (ZFSet.mem_inter.mp h).1)
  have h3 := hB.2.2 (T \ (A ∩ B)) hdiffM hdiffSub
  rw [hTBs, hTBc] at h3
  rw [hT_AB, h1, h2, h3, add_assoc, add_comm (zfLebesgueOuterMeasure M ((T ∩ B) \ A))]

theorem IsZFLebesgueMeasurable.sdiff {M : ZFClass.{u}} (hM : M.IsZFModel) {A B : ZFSet.{u}}
    (hA : IsZFLebesgueMeasurable M A) (hB : IsZFLebesgueMeasurable M B) :
    IsZFLebesgueMeasurable M (A \ B) := by
  let hrud := hM.isRudimentaryClosed
  refine ⟨hrud.sdiff_mem hA.1 hB.1, fun _ h ↦ hA.2.1 (ZFSet.mem_sdiff.mp h).1,
    fun T hTM hTsub ↦ ?_⟩
  have hTA : T ∩ A ∈ M := hrud.inter_mem hTM hA.1
  have hT_AB : T ∩ (A \ B) = (T ∩ A) \ B := by
    ext x; simp only [ZFSet.mem_inter, ZFSet.mem_sdiff]; tauto
  have hdiffM : T \ (A \ B) ∈ M := hrud.sdiff_mem hTM (hrud.sdiff_mem hA.1 hB.1)
  have hdiffSub : T \ (A \ B) ⊆ realsZF M := fun _ h ↦ hTsub (ZFSet.mem_sdiff.mp h).1
  have hAs : (T \ (A \ B)) ∩ A = (T ∩ A) ∩ B := by
    ext x; simp only [ZFSet.mem_inter, ZFSet.mem_sdiff]; tauto
  have hAc : (T \ (A \ B)) \ A = T \ A := by
    ext x; simp only [ZFSet.mem_sdiff]; tauto
  have h1 := hA.2.2 T hTM hTsub
  have h2 := hB.2.2 (T ∩ A) hTA (fun _ h ↦ hTsub (ZFSet.mem_inter.mp h).1)
  have h3 := hA.2.2 (T \ (A \ B)) hdiffM hdiffSub
  rw [hAs, hAc] at h3
  rw [hT_AB, h1, h2, h3, add_comm (zfLebesgueOuterMeasure M ((T ∩ A) ∩ B))
    (zfLebesgueOuterMeasure M ((T ∩ A) \ B)), add_assoc]

theorem IsZFLebesgueMeasurable.union {M : ZFClass.{u}} (hM : M.IsZFModel) {A B : ZFSet.{u}}
    (hA : IsZFLebesgueMeasurable M A) (hB : IsZFLebesgueMeasurable M B) :
    IsZFLebesgueMeasurable M (A ∪ B) := by
  let hrud := hM.isRudimentaryClosed
  refine ⟨hrud.union_mem hA.1 hB.1,
    fun _ hx ↦ (ZFSet.mem_union.mp hx).elim (fun h ↦ hA.2.1 h) (fun h ↦ hB.2.1 h),
    fun T hTM hTsub ↦ ?_⟩
  have h1 := hA.2.2 T hTM hTsub
  have hdiffM : T \ A ∈ M := hrud.sdiff_mem hTM hA.1
  have hdiffSub : T \ A ⊆ realsZF M := fun _ h ↦ hTsub (ZFSet.mem_sdiff.mp h).1
  have h2 := hB.2.2 (T \ A) hdiffM hdiffSub
  have hT_AB : T ∩ (A ∪ B) = (T ∩ A) ∪ ((T \ A) ∩ B) := by
    ext x; simp only [ZFSet.mem_inter, ZFSet.mem_union, ZFSet.mem_sdiff]; tauto
  have hT_ABs : (T ∩ (A ∪ B)) ∩ A = T ∩ A := by
    ext x; simp only [ZFSet.mem_inter, ZFSet.mem_union]; tauto
  have hT_ABc : (T ∩ (A ∪ B)) \ A = (T \ A) ∩ B := by
    ext x; simp only [ZFSet.mem_inter, ZFSet.mem_union, ZFSet.mem_sdiff]; tauto
  have h3 := hA.2.2 (T ∩ (A ∪ B)) (hrud.inter_mem hTM (hrud.union_mem hA.1 hB.1))
    (fun _ h ↦ hTsub (ZFSet.mem_inter.mp h).1)
  rw [hT_ABs, hT_ABc] at h3
  have hrest : T \ (A ∪ B) = (T \ A) \ B := by
    ext x; simp only [ZFSet.mem_sdiff, ZFSet.mem_union]; tauto
  rw [h3, hrest, h1, h2, add_assoc]

attribute [nolint defsWithUnderscore]
  zfToReal IsZFIntervalSeq zfIntervalEndpoints zfIntervalTermLen zfIntervalSeqLength
  IsZFIntervalCover zfLebesgueOuterMeasure IsZFLebesgueMeasurable zfOpenInterval
  zfClosedInterval zfLebesgueMeasure zfTranslate

end Papers.arxiv_2309_06116

