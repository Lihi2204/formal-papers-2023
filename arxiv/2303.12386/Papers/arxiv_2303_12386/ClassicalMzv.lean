module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization

/-!
# Classical Multiple Zeta Value Algebra Setup (Satoh's Convention)

Formalization of Section 2.1 of Masataka Satoh, *Generalized quasi-shuffle products*
(`arXiv:2303.12386v1`, lines 273–375), bridging Satoh's convention $z_k = x^{k-1} y$ with
Hoffman's convention $z_k = y x^{k-1}$ in `PaperLib.NumberTheory.MultipleZeta` via word reversal.

## Main declarations

- `satohX`, `satohY`, `satohZ`, `IsSatohOneWord`, `IsSatohZeroWord`, `SatohOne`, `SatohZero`:
  generators $x, y$, $z_k = x^{k-1} y$, word predicates, and submodules
  $\mathfrak{H}^1 = \mathbb{Q} + \mathfrak{H} y$ and
  $\mathfrak{H}^0 = \mathbb{Q} + x\mathfrak{H} y$.
- `satohWordOfIndex`, `satohPosIndexEquiv`: bijection
  $\mathbb{N}_+^* \simeq \{w \in \{x, y\}^* \mid w \in \mathfrak{H}^1\}$ sending
  $[k_1, \dots, k_r] \mapsto x^{k_1 - 1} y \cdots x^{k_r - 1} y$.
- `wordRev`, `algRev`, `algRevSatohOneEquiv`, `algRevSatohZeroEquiv`: word-reversal monoid
  anti-isomorphism and $\mathbb{Q}$-linear involution mapping $\mathfrak{H}^1, \mathfrak{H}^0$
  onto Hoffman's $\mathfrak{H}^1, \mathfrak{H}^0$ with `algRev (satohZ k) = hoffmanZ k`.
- `satohStuffle`, `satohStuffle_comm`, `satohStuffle_assoc`, `satohStuffle_mem_satohOne`,
  `satohStuffle_mem_satohZero`, `algRev_satohStuffle`, `satohShuffle`, `satohShuffle_comm`,
  `satohShuffle_assoc`, `satohShuffle_mem_satohOne`, `satohShuffle_mem_satohZero`,
  `algRev_satohShuffle`: Satoh's stuffle ($\ast$) and shuffle ($\shuffle$) products.
- `satohZeta`, `satohZeta_stuffle`, `satohZeta_shuffle`: MZV evaluation map
  $\zeta : \mathfrak{H}^0 \to \mathbb{R}$ and its multiplicativity for $\ast$ and $\shuffle$.
- `satohTau`, `satohTau_mul`, `satohTau_involutive`, `satohTau_mem_satohZero`,
  `satohShuffle_satohTau`: duality anti-automorphism $\tau : \mathfrak{H} \to \mathfrak{H}$
  exchanging $x \leftrightarrow y$.
- `finiteDoubleShuffle`, `satohZeta_finiteDoubleShuffle`,
  `finiteDoubleShuffle_satohZ_two_three`, `multipleZeta_example_three_two_four_one_five`:
  finite double shuffle $\mathrm{ds}(w, v)$ and $2\zeta(3, 2) + 6\zeta(4, 1) - \zeta(5) = 0$.

## Source correspondence

Section 2.1 (lines 273–375) of `main.tex`:
- Items i)–ii) (lines 273–282): `satohX`, `satohY`, `satohZ`, `IsSatohOneWord`, `IsSatohZeroWord`,
  `SatohOne`, `SatohZero`, `satohPosIndexEquiv`.
- Stuffle $\ast$ & zeta-multiplicativity (lines 284–310): `satohStuffle`,
  `satohStuffle_posIndex_cons_cons`, `satohStuffle_comm`, `satohStuffle_assoc`,
  `satohStuffle_mem_satohOne`, `satohStuffle_mem_satohZero`, `satohZeta`,
  `satohZeta_wordOfIndex`, `satohZeta_stuffle`.
- Shuffle $\shuffle$ & zeta-multiplicativity (lines 313–330): `satohShuffle`,
  `satohShuffle_of_mul_single`, `satohShuffle_comm`, `satohShuffle_assoc`,
  `satohShuffle_mem_satohOne`, `satohShuffle_mem_satohZero`, `satohZeta_shuffle`.
- Anti-automorphism $\tau$ (lines 332–342) & line 1323: `satohTau`, `satohTau_mul`,
  `satohTau_involutive`, `satohTau_mem_satohZero`, `satohShuffle_satohTau`.
- Double shuffle $\mathrm{ds}$ & example (lines 353–374): `finiteDoubleShuffle`,
  `satohZeta_finiteDoubleShuffle`, `finiteDoubleShuffle_satohZ_two_three`,
  `multipleZeta_example_three_two_four_one_five`.

## Formalization notes

None in Section 2.1 (lines 273–375).
-/

public section

namespace Papers.arxiv_2303_12386

open MultipleZeta

/-! ### Section 1: Generators, Submodules, Word Reversal, and Index Bijection -/
section WordsAndReversal

/-- The generator $x \in \mathfrak{H} = \mathbb{Q}\langle x, y \rangle$. -/
noncomputable def satohX : HoffmanAlgebra := hoffmanX
/-- The generator $y \in \mathfrak{H} = \mathbb{Q}\langle x, y \rangle$. -/
noncomputable def satohY : HoffmanAlgebra := hoffmanY
/-- The generator $z_k = x^{k-1} y \in \mathfrak{H}$ in Satoh's convention ($k \ge 1$). -/
noncomputable def satohZ (k : ℕ) : HoffmanAlgebra := satohX ^ (k - 1) * satohY
lemma satohX_def : satohX = hoffmanX := by rfl
lemma satohY_def : satohY = hoffmanY := by rfl
lemma satohZ_def (k : ℕ) : satohZ k = satohX ^ (k - 1) * satohY := by rfl

/-- A word $w \in \{x, y\}^*$ lies in Satoh's $\mathfrak{H}^1$ iff $w = 1$ or $w$ ends with $y$. -/
@[expose] def IsSatohOneWord (w : HoffmanWord) : Prop := w = 1 ∨ w.toList.getLast? = some .y
/-- A word $w \in \{x, y\}^*$ lies in Satoh's $\mathfrak{H}^0$ iff $w = 1$ or $w$ starts with $x$
and ends with $y$. -/
@[expose] def IsSatohZeroWord (w : HoffmanWord) : Prop :=
  w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y)
@[simp, grind =] lemma isSatohOneWord_iff (w : HoffmanWord) :
    IsSatohOneWord w ↔ w = 1 ∨ w.toList.getLast? = some .y := Iff.rfl
@[simp, grind =] lemma isSatohZeroWord_iff (w : HoffmanWord) :
    IsSatohZeroWord w ↔ w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y) :=
  Iff.rfl
instance instDecidablePredIsSatohOneWord : DecidablePred IsSatohOneWord := fun w ↦ by
  rw [isSatohOneWord_iff]; infer_instance
instance instDecidablePredIsSatohZeroWord : DecidablePred IsSatohZeroWord := fun w ↦ by
  rw [isSatohZeroWord_iff]; infer_instance
lemma isSatohZeroWord_imp_one {w : HoffmanWord} (hw : IsSatohZeroWord w) :
    IsSatohOneWord w := hw.elim Or.inl (fun h ↦ Or.inr h.2)
lemma isSatohOneWord_one : IsSatohOneWord 1 := Or.inl rfl
lemma isSatohZeroWord_one : IsSatohZeroWord 1 := Or.inl rfl

/-- Word-level reversal `FreeMonoid.ofList w.toList.reverse` on `HoffmanWord`. -/
def wordRevList (w : HoffmanWord) : HoffmanWord := FreeMonoid.ofList w.toList.reverse
@[simp] lemma wordRevList_one : wordRevList 1 = 1 := by rfl
@[simp] lemma wordRevList_of (a : HoffmanLetter) :
    wordRevList (FreeMonoid.of a) = FreeMonoid.of a := by rfl
lemma wordRevList_mul (u v : HoffmanWord) :
    wordRevList (u * v) = wordRevList v * wordRevList u := by
  apply FreeMonoid.ext; simp [wordRevList, FreeMonoid.toList_mul]
@[simp] lemma wordRevList_involutive (w : HoffmanWord) : wordRevList (wordRevList w) = w := by
  apply FreeMonoid.ext; simp [wordRevList]
private lemma wordRevList_of_x_pow (n : ℕ) :
    wordRevList (FreeMonoid.of HoffmanLetter.x ^ n) = FreeMonoid.of .x ^ n := by
  induction n with
  | zero => rfl
  | succ m ih => conv_lhs => rw [pow_succ, wordRevList_mul, wordRevList_of, ih]; rw [← pow_succ']
private lemma wordRevList_eq_one_iff (w : HoffmanWord) : wordRevList w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by simpa using congrArg wordRevList h, fun h ↦ by simp [h]⟩
/-- Word reversal exchanges `IsSatohOneWord` and `IsHoffmanOneWord`. -/
lemma isHoffmanOneWord_wordRevList_iff (w : HoffmanWord) :
    IsHoffmanOneWord (wordRevList w) ↔ IsSatohOneWord w := by
  rw [isHoffmanOneWord_iff, isSatohOneWord_iff, wordRevList_eq_one_iff]
  simp [wordRevList, List.head?_reverse]
/-- Word reversal exchanges `IsSatohZeroWord` and `IsHoffmanZeroWord`. -/
lemma isHoffmanZeroWord_wordRevList_iff (w : HoffmanWord) :
    IsHoffmanZeroWord (wordRevList w) ↔ IsSatohZeroWord w := by
  rw [isHoffmanZeroWord_iff, isSatohZeroWord_iff, wordRevList_eq_one_iff]
  simp [wordRevList, List.head?_reverse, List.getLast?_reverse, and_comm]
/-- Word-reversal monoid isomorphism `HoffmanWord ≃* HoffmanWordᵐᵒᵖ`. -/
def wordRev : HoffmanWord ≃* HoffmanWordᵐᵒᵖ where
  toFun w := MulOpposite.op (wordRevList w)
  invFun w := wordRevList w.unop
  left_inv w := wordRevList_involutive w
  right_inv w := MulOpposite.unop_injective (wordRevList_involutive w.unop)
  map_mul' u v := by simp [wordRevList_mul, MulOpposite.op_mul]
/-- Satoh's submodule $\mathfrak{H}^1 = \mathbb{Q} + \mathfrak{H} y \subseteq \mathfrak{H}$. -/
noncomputable def SatohOne : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsSatohOneWord w}
/-- Satoh's submodule $\mathfrak{H}^0 = \mathbb{Q} + x\mathfrak{H} y \subseteq \mathfrak{H}$. -/
noncomputable def SatohZero : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsSatohZeroWord w}
lemma satohOne_def :
    SatohOne = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsSatohOneWord w} := by rfl
lemma satohZero_def :
    SatohZero = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsSatohZeroWord w} := by rfl
private lemma mem_supported_iff_coeff {S : Set HoffmanWord} {f : HoffmanAlgebra} :
    f ∈ MonoidAlgebra.supported ℚ ℚ S ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → w ∈ S := by
  rw [MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

@[simp, grind =] lemma mem_satohOne_iff {f : HoffmanAlgebra} :
    f ∈ SatohOne ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsSatohOneWord w := mem_supported_iff_coeff
@[simp, grind =] lemma mem_satohZero_iff {f : HoffmanAlgebra} :
    f ∈ SatohZero ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsSatohZeroWord w := mem_supported_iff_coeff
/-- Inclusion $\mathfrak{H}^0 \subseteq \mathfrak{H}^1$. -/
lemma satohZero_le_satohOne : SatohZero ≤ SatohOne :=
  fun _ hf ↦ mem_satohOne_iff.mpr fun w hw ↦
    isSatohZeroWord_imp_one (mem_satohZero_iff.mp hf w hw)

private lemma single_mem_supported_of {S : Set HoffmanWord} {w : HoffmanWord} (hw : w ∈ S) (c : ℚ) :
    MonoidAlgebra.single w c ∈ MonoidAlgebra.supported ℚ ℚ S := by
  rw [MonoidAlgebra.mem_supported']; intro w' hnw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hw) hnw'

lemma single_mem_satohOne {w : HoffmanWord} (hw : IsSatohOneWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ SatohOne := single_mem_supported_of hw c
lemma single_mem_satohZero {w : HoffmanWord} (hw : IsSatohZeroWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ SatohZero := single_mem_supported_of hw c
lemma one_mem_satohOne : (1 : HoffmanAlgebra) ∈ SatohOne :=
  single_mem_satohOne isSatohOneWord_one 1
lemma one_mem_satohZero : (1 : HoffmanAlgebra) ∈ SatohZero :=
  single_mem_satohZero isSatohZeroWord_one 1

/-- $\mathbb{Q}$-linear algebra anti-involution `algRev : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra`
induced by word reversal. -/
noncomputable def algRev : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (wordRevList w) 1

@[simp, grind =] lemma algRev_single (w : HoffmanWord) (c : ℚ) :
    algRev (MonoidAlgebra.single w c) = MonoidAlgebra.single (wordRevList w) c := by
  rw [algRev, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
/-- `algRev` is an involution on $\mathfrak{H}$. -/
@[simp, grind =] theorem algRev_involutive (f : HoffmanAlgebra) : algRev (algRev f) = f := by
  have hlin : algRev.comp algRev = LinearMap.id := by ext w; simp [algRev_single]
  exact LinearMap.congr_fun hlin f
@[simp] lemma algRev_one : algRev 1 = 1 := by
  change algRev (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1; simp

private lemma anti_mul_of_word {φ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra}
    {ψ : HoffmanWord → HoffmanWord}
    (hsingle : ∀ w c, φ (MonoidAlgebra.single w c) = MonoidAlgebra.single (ψ w) c)
    (hmul : ∀ u v, ψ (u * v) = ψ v * ψ u) (f g : HoffmanAlgebra) :
    φ (f * g) = φ g * φ f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle,
    MonoidAlgebra.single_mul_single, hmul, mul_comm (f.coeff v) (g.coeff u)]

/-- `algRev` reverses multiplication: $\mathrm{rev}(fg) = \mathrm{rev}(g)\mathrm{rev}(f)$. -/
theorem algRev_mul (f g : HoffmanAlgebra) : algRev (f * g) = algRev g * algRev f :=
  anti_mul_of_word algRev_single wordRevList_mul f g
@[simp] lemma algRev_satohX : algRev satohX = hoffmanX := by
  rw [satohX_def, hoffmanX_def, algRev_single, wordRevList_of]
@[simp] lemma algRev_satohY : algRev satohY = hoffmanY := by
  rw [satohY_def, hoffmanY_def, algRev_single, wordRevList_of]
/-- `algRev` maps `satohZ k` ($x^{k-1} y$) to `hoffmanZ k` ($y x^{k-1}$). -/
@[simp, grind =] theorem algRev_satohZ (k : ℕ) : algRev (satohZ k) = hoffmanZ k := by
  have hxpow : satohX ^ (k - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (k - 1)) 1 := by
    rw [satohX_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  rw [satohZ_def, satohY_def, hoffmanY_def, hxpow, MonoidAlgebra.single_mul_single, one_mul,
    algRev_single, wordRevList_mul, wordRevList_of, wordRevList_of_x_pow, hoffmanZ_def,
    hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, one_mul]

private lemma algRev_mem_supported_iff {S T : Set HoffmanWord}
    (hiff : ∀ w, wordRevList w ∈ T ↔ w ∈ S) {f : HoffmanAlgebra} :
    algRev f ∈ MonoidAlgebra.supported ℚ ℚ T ↔ f ∈ MonoidAlgebra.supported ℚ ℚ S := by
  have map_mem {A B : Set HoffmanWord} (hAB : ∀ w ∈ A, wordRevList w ∈ B)
      {g : HoffmanAlgebra} (hg : g ∈ MonoidAlgebra.supported ℚ ℚ A) :
      algRev g ∈ MonoidAlgebra.supported ℚ ℚ B := by
    rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_; rw [algRev_single]
    exact single_mem_supported_of (hAB w
      (mem_supported_iff_coeff.mp hg w (Finsupp.mem_support_iff.mp hw))) _
  refine ⟨fun h ↦ algRev_involutive f ▸ map_mem (fun w hw ↦ ?_) h,
    map_mem fun w hw ↦ (hiff w).mpr hw⟩
  rw [← hiff, wordRevList_involutive]; exact hw

/-- `algRev f ∈ HoffmanOne` if and only if `f ∈ SatohOne`. -/
theorem algRev_mem_hoffmanOne_iff {f : HoffmanAlgebra} :
    algRev f ∈ HoffmanOne ↔ f ∈ SatohOne :=
  algRev_mem_supported_iff isHoffmanOneWord_wordRevList_iff
/-- `algRev f ∈ HoffmanZero` if and only if `f ∈ SatohZero`. -/
theorem algRev_mem_hoffmanZero_iff {f : HoffmanAlgebra} :
    algRev f ∈ HoffmanZero ↔ f ∈ SatohZero :=
  algRev_mem_supported_iff isHoffmanZeroWord_wordRevList_iff

/-- Linear isomorphism `M ≃ₗ[ℚ] N` induced by `algRev` when `algRev` maps `M` onto `N`. -/
noncomputable def algRevSubmoduleEquiv {M N : Submodule ℚ HoffmanAlgebra}
    (hiff : ∀ f, algRev f ∈ N ↔ f ∈ M) : M ≃ₗ[ℚ] N where
  toFun f := ⟨algRev f.1, (hiff f.1).mpr f.2⟩
  invFun g := ⟨algRev g.1, (hiff (algRev g.1)).mp (by simp [g.2])⟩
  map_add' f g := Subtype.ext (map_add algRev f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul algRev c f.1)
  left_inv f := Subtype.ext (algRev_involutive f.1)
  right_inv g := Subtype.ext (algRev_involutive g.1)

/-- Linear isomorphism `SatohOne ≃ₗ[ℚ] HoffmanOne` induced by `algRev`. -/
noncomputable def algRevSatohOneEquiv : SatohOne ≃ₗ[ℚ] HoffmanOne :=
  algRevSubmoduleEquiv fun _ ↦ algRev_mem_hoffmanOne_iff
/-- Linear isomorphism `SatohZero ≃ₗ[ℚ] HoffmanZero` induced by `algRev`. -/
noncomputable def algRevSatohZeroEquiv : SatohZero ≃ₗ[ℚ] HoffmanZero :=
  algRevSubmoduleEquiv fun _ ↦ algRev_mem_hoffmanZero_iff

/-- Convert a list of natural numbers $k = [k_1, \dots, k_r]$ into the word
$x^{k_1 - 1} y \cdots x^{k_r - 1} y$ in Satoh's convention. -/
def satohWordOfIndex : List ℕ → HoffmanWord
  | [] => 1
  | k :: ks => FreeMonoid.of .x ^ (k - 1) * FreeMonoid.of .y * satohWordOfIndex ks

@[simp] lemma satohWordOfIndex_nil : satohWordOfIndex [] = 1 := by rfl
@[simp] lemma satohWordOfIndex_cons (k : ℕ) (ks : List ℕ) :
    satohWordOfIndex (k :: ks) =
      FreeMonoid.of .x ^ (k - 1) * FreeMonoid.of .y * satohWordOfIndex ks := by rfl
lemma satohWordOfIndex_append (k l : List ℕ) :
    satohWordOfIndex (k ++ l) = satohWordOfIndex k * satohWordOfIndex l := by
  induction k with | nil => simp | cons a ks ih => simp [ih, mul_assoc]
/-- Word reversal maps `satohWordOfIndex k` to `hoffmanWordOfIndex k.reverse`. -/
lemma wordRevList_satohWordOfIndex (k : List ℕ) :
    wordRevList (satohWordOfIndex k) = hoffmanWordOfIndex k.reverse := by
  induction k with
  | nil => rfl
  | cons a ks ih =>
    simp only [satohWordOfIndex_cons, wordRevList_mul, wordRevList_of, wordRevList_of_x_pow, ih,
      List.reverse_cons, hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one]
/-- Every word `satohWordOfIndex k` lies in Satoh's $\mathfrak{H}^1$. -/
lemma isSatohOneWord_wordOfIndex (k : List ℕ) : IsSatohOneWord (satohWordOfIndex k) := by
  rw [← isHoffmanOneWord_wordRevList_iff, wordRevList_satohWordOfIndex]
  exact isHoffmanOneWord_wordOfIndex k.reverse

/-- Bijection `List ℕ+ ≃ {w : HoffmanWord // IsSatohOneWord w}` sending
$[k_1, \dots, k_r] \mapsto x^{k_1 - 1} y \cdots x^{k_r - 1} y$. -/
def satohPosIndexEquiv : List ℕ+ ≃ {w : HoffmanWord // IsSatohOneWord w} where
  toFun ks := ⟨satohWordOfIndex (ks.map PNat.val), isSatohOneWord_wordOfIndex _⟩
  invFun w := (hoffmanPosIndexEquiv.symm
    ⟨wordRevList w.1, (isHoffmanOneWord_wordRevList_iff w.1).mpr w.2⟩).reverse
  left_inv ks := by
    have hsub : (⟨wordRevList (satohWordOfIndex (ks.map PNat.val)),
        (isHoffmanOneWord_wordRevList_iff _).mpr (isSatohOneWord_wordOfIndex _)⟩ :
        {w : HoffmanWord // IsHoffmanOneWord w}) = hoffmanPosIndexEquiv ks.reverse :=
      Subtype.ext (by simp [wordRevList_satohWordOfIndex, hoffmanPosIndexEquiv_apply])
    dsimp only; rw [hsub, Equiv.symm_apply_apply, List.reverse_reverse]
  right_inv w := by
    ext1; dsimp only
    let hw : {w' : HoffmanWord // IsHoffmanOneWord w'} :=
      ⟨wordRevList w.1, (isHoffmanOneWord_wordRevList_iff w.1).mpr w.2⟩
    have hrks : hoffmanWordOfIndex ((hoffmanPosIndexEquiv.symm hw).map PNat.val) =
        wordRevList w.1 := congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply hw)
    rw [← wordRevList_involutive (satohWordOfIndex _), wordRevList_satohWordOfIndex,
      List.map_reverse, List.reverse_reverse, hrks, wordRevList_involutive]

@[simp, grind =] lemma satohPosIndexEquiv_apply (ks : List ℕ+) :
    (satohPosIndexEquiv ks).1 = satohWordOfIndex (ks.map PNat.val) := by rfl

lemma single_satohPosIndex_cons (a : ℕ+) (ks : List ℕ+) :
    MonoidAlgebra.single (satohPosIndexEquiv (a :: ks)).1 (1 : ℚ) =
      satohZ a.val * MonoidAlgebra.single (satohPosIndexEquiv ks).1 1 := by
  have hxpow : satohX ^ (a.val - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (a.val - 1)) 1 := by
    rw [satohX_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  rw [satohPosIndexEquiv_apply, List.map_cons, satohWordOfIndex_cons, satohZ_def,
    satohY_def, hoffmanY_def, hxpow, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, one_mul, satohPosIndexEquiv_apply]

end WordsAndReversal

/-! ### Section 2: Satoh's Stuffle and Shuffle Products -/

section SatohProducts

private lemma bilinear_conj_word_list
    {φ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra} {ψ : HoffmanWord → HoffmanWord}
    (hsingle : ∀ w c, φ (MonoidAlgebra.single w c) = MonoidAlgebra.single (ψ w) c)
    {B₁ B₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra}
    {W₁ W₂ : HoffmanWord → HoffmanWord → List HoffmanWord}
    (hB₁ : ∀ u v c d, B₁ (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((W₁ u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum)
    (hB₂ : ∀ u v c d, B₂ (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((W₂ u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum)
    (hperm : ∀ u v, List.Perm ((W₁ u v).map ψ) (W₂ (ψ u) (ψ v)))
    (f g : HoffmanAlgebra) : φ (B₁ f g) = B₂ (φ f) (φ g) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hB₁, hsingle, hsingle, hB₂, map_smul]; congr 1
  have hmap (L : List HoffmanWord) :
      φ ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
        ((L.map ψ).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons w ws ih => simp [List.map_cons, List.sum_cons, map_add, hsingle, ih]
  rw [hmap]; exact ((hperm u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq

/-- Word-level Satoh stuffle list obtained by conjugating `wordStuffle` by word reversal. -/
def satohWordStuffle (u v : HoffmanWord) : List HoffmanWord :=
  (wordStuffle (wordRevList u) (wordRevList v)).map wordRevList

/-- Satoh's $\mathbb{Q}$-bilinear stuffle product $\ast : \mathfrak{H} \to \mathfrak{H} \to
\mathfrak{H}$ satisfying $z_i w \ast z_j v = z_i(w \ast z_j v) + z_j(z_i w \ast v) +
z_{i+j}(w \ast v)$ on $\mathfrak{H}^1$. -/
noncomputable def satohStuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanBilinearLift fun u v ↦
    ((satohWordStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

@[simp, grind =] lemma satohStuffle_single (u v : HoffmanWord) (c d : ℚ) :
    satohStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((satohWordStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum :=
  hoffmanBilinearLift_single _ u v c d

/-- Word reversal intertwines `satohStuffle` with `MultipleZeta.hoffmanStuffle`. -/
theorem algRev_satohStuffle (f g : HoffmanAlgebra) :
    algRev (satohStuffle f g) = hoffmanStuffle (algRev f) (algRev g) :=
  bilinear_conj_word_list algRev_single satohStuffle_single hoffmanStuffle_single
    (fun u v ↦ by
      simp only [satohWordStuffle, List.map_map, Function.comp_def, wordRevList_involutive]
      rw [List.map_id']) f g
lemma satohStuffle_eq_algRev_hoffmanStuffle (f g : HoffmanAlgebra) :
    satohStuffle f g = algRev (hoffmanStuffle (algRev f) (algRev g)) := by
  rw [← algRev_satohStuffle, algRev_involutive]
lemma satohStuffle_one_left {f : HoffmanAlgebra} (hf : f ∈ SatohOne) :
    satohStuffle 1 f = f := by
  rw [satohStuffle_eq_algRev_hoffmanStuffle, algRev_one,
    hoffmanStuffle_one_left (algRev_mem_hoffmanOne_iff.mpr hf), algRev_involutive]
lemma satohStuffle_one_right {f : HoffmanAlgebra} (hf : f ∈ SatohOne) :
    satohStuffle f 1 = f := by
  rw [satohStuffle_eq_algRev_hoffmanStuffle, algRev_one,
    hoffmanStuffle_one_right (algRev_mem_hoffmanOne_iff.mpr hf), algRev_involutive]
/-- Commutativity of Satoh's stuffle product on $\mathfrak{H}$. -/
theorem satohStuffle_comm (f g : HoffmanAlgebra) : satohStuffle f g = satohStuffle g f := by
  rw [satohStuffle_eq_algRev_hoffmanStuffle, hoffmanStuffle_comm,
    ← satohStuffle_eq_algRev_hoffmanStuffle]
/-- Associativity of Satoh's stuffle product on $\mathfrak{H}$. -/
theorem satohStuffle_assoc (f g h : HoffmanAlgebra) :
    satohStuffle (satohStuffle f g) h = satohStuffle f (satohStuffle g h) := by
  rw [satohStuffle_eq_algRev_hoffmanStuffle, satohStuffle_eq_algRev_hoffmanStuffle f g,
    algRev_involutive, hoffmanStuffle_assoc, satohStuffle_eq_algRev_hoffmanStuffle g h,
    satohStuffle_eq_algRev_hoffmanStuffle f _, algRev_involutive]
/-- Closure of `SatohOne` under `satohStuffle`. -/
theorem satohStuffle_mem_satohOne (f g : HoffmanAlgebra) : satohStuffle f g ∈ SatohOne := by
  rw [← algRev_mem_hoffmanOne_iff, algRev_satohStuffle]; exact hoffmanStuffle_mem_hoffmanOne _ _
/-- Closure of `SatohZero` under `satohStuffle`. -/
theorem satohStuffle_mem_satohZero {f g : HoffmanAlgebra}
    (hf : f ∈ SatohZero) (hg : g ∈ SatohZero) : satohStuffle f g ∈ SatohZero := by
  rw [← algRev_mem_hoffmanZero_iff, algRev_satohStuffle]
  exact hoffmanStuffle_mem_hoffmanZero
    (algRev_mem_hoffmanZero_iff.mpr hf) (algRev_mem_hoffmanZero_iff.mpr hg)

private lemma indexStuffle_append_singleton (u v : List ℕ+) (a b : ℕ+) :
    List.Perm (indexStuffle (u ++ [a]) (v ++ [b]))
      ((indexStuffle u (v ++ [b])).map (· ++ [a]) ++
        (indexStuffle (u ++ [a]) v).map (· ++ [b]) ++
        (indexStuffle u v).map (· ++ [a + b])) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [List.nil_append, indexStuffle_cons_cons, indexStuffle_nil_left,
        indexStuffle_nil_right, List.map_singleton, List.cons_append]
      exact List.Perm.swap [b, a] [a, b] [[a + b]]
    | cons d vs ihv =>
      have ih1 := ((List.Perm.refl [a :: d :: (vs ++ [b])]).append (ihv.map (d :: ·))).append
        (List.Perm.refl [(a + d) :: (vs ++ [b])])
      rw [← Multiset.coe_eq_coe] at ih1 ⊢
      simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
        indexStuffle_nil_left, List.map_singleton] at ih1 ⊢
      simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
        List.cons_append] at ih1 ⊢
      rw [ih1]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
  | cons c us ihu =>
    induction v with
    | nil =>
      have ih1 := (((ihu []).map (c :: ·)).append
        (List.Perm.refl [b :: c :: (us ++ [a])])).append
        (List.Perm.refl [(c + b) :: (us ++ [a])])
      rw [← Multiset.coe_eq_coe] at ih1 ⊢
      simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
        indexStuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
        Function.comp_def] at ih1 ⊢
      rw [ih1]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    | cons d vs ihv =>
      have ih1 := (((ihu (d :: vs)).map (c :: ·)).append (ihv.map (d :: ·))).append
        ((ihu vs).map ((c + d) :: ·))
      rw [← Multiset.coe_eq_coe] at ih1 ⊢
      simp only [List.cons_append, indexStuffle_cons_cons, List.map_append, List.map_map,
        Function.comp_def] at ih1 ⊢
      rw [ih1]; simp only [← Multiset.coe_add]; abel

/-- Defining stuffle recurrence $z_i w \ast z_j v = z_i(w \ast z_j v) + z_j(z_i w \ast v) +
z_{i+j}(w \ast v)$ on basis words of `SatohOne`. -/
theorem satohStuffle_posIndex_cons_cons (i j : ℕ+) (u v : List ℕ+) :
    satohStuffle (MonoidAlgebra.single (satohPosIndexEquiv (i :: u)).1 1)
        (MonoidAlgebra.single (satohPosIndexEquiv (j :: v)).1 1) =
      satohZ i.val * satohStuffle (MonoidAlgebra.single (satohPosIndexEquiv u).1 1)
          (MonoidAlgebra.single (satohPosIndexEquiv (j :: v)).1 1) +
        satohZ j.val * satohStuffle (MonoidAlgebra.single (satohPosIndexEquiv (i :: u)).1 1)
          (MonoidAlgebra.single (satohPosIndexEquiv v).1 1) +
        satohZ (i + j).val * satohStuffle (MonoidAlgebra.single (satohPosIndexEquiv u).1 1)
          (MonoidAlgebra.single (satohPosIndexEquiv v).1 1) := by
  have hrev (ks : List ℕ+) : algRev (MonoidAlgebra.single (satohPosIndexEquiv ks).1 1) =
      MonoidAlgebra.single (hoffmanPosIndexEquiv ks.reverse).1 1 := by
    rw [algRev_single, satohPosIndexEquiv_apply, wordRevList_satohWordOfIndex,
      hoffmanPosIndexEquiv_apply, List.map_reverse]
  have hsum_rev (L : List (List ℕ+)) :
      algRev ((L.map fun ms ↦ MonoidAlgebra.single (hoffmanPosIndexEquiv ms).1 (1 : ℚ)).sum) =
        (L.map fun ms ↦ MonoidAlgebra.single (satohPosIndexEquiv ms.reverse).1 (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons ms rest ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih]
      simp only [List.map_cons, List.sum_cons, algRev_single, hoffmanPosIndexEquiv_apply,
        satohPosIndexEquiv_apply]
      congr 2; rw [← wordRevList_involutive (satohWordOfIndex (ms.reverse.map PNat.val)),
        wordRevList_satohWordOfIndex, List.map_reverse, List.reverse_reverse]
  have hst (as bs : List ℕ+) :
      satohStuffle (MonoidAlgebra.single (satohPosIndexEquiv as).1 1)
          (MonoidAlgebra.single (satohPosIndexEquiv bs).1 1) =
        ((indexStuffle as.reverse bs.reverse).map fun ms ↦
          MonoidAlgebra.single (satohPosIndexEquiv ms.reverse).1 (1 : ℚ)).sum := by
    rw [satohStuffle_eq_algRev_hoffmanStuffle, hrev, hrev, hoffmanStuffle_posIndex_single,
      hsum_rev]
  have hmul_sum (a : ℕ+) (L : List (List ℕ+)) :
      (L.map fun ms ↦ MonoidAlgebra.single (satohPosIndexEquiv (a :: ms.reverse)).1 (1 : ℚ)).sum =
        satohZ a.val *
          (L.map fun ms ↦ MonoidAlgebra.single (satohPosIndexEquiv ms.reverse).1 (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons ms rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih,
        single_satohPosIndex_cons]
  rw [hst (i :: u) (j :: v), List.reverse_cons, List.reverse_cons,
    ((indexStuffle_append_singleton u.reverse v.reverse i j).map fun ms ↦
      MonoidAlgebra.single (satohPosIndexEquiv ms.reverse).1 (1 : ℚ)).sum_eq]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.singleton_append, hst, hmul_sum]

/-- Satoh's $\mathbb{Q}$-bilinear shuffle product $\shuffle : \mathfrak{H} \to \mathfrak{H} \to
\mathfrak{H}$ satisfying $\alpha w \shuffle \beta v = \alpha(w \shuffle \beta v) +
\beta(\alpha w \shuffle v)$ for letters $\alpha, \beta \in \{x, y\}$. -/
noncomputable def satohShuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanShuffle

lemma satohShuffle_def : satohShuffle = hoffmanShuffle := by rfl
@[simp] lemma satohShuffle_one_left (f : HoffmanAlgebra) : satohShuffle 1 f = f :=
  hoffmanShuffle_one_left f
@[simp] lemma satohShuffle_one_right (f : HoffmanAlgebra) : satohShuffle f 1 = f :=
  hoffmanShuffle_one_right f
lemma satohShuffle_of_mul_single (a b : HoffmanLetter) (u v : HoffmanWord) :
    satohShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
        (MonoidAlgebra.single (FreeMonoid.of b * v) 1) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 *
          satohShuffle (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single (FreeMonoid.of b * v) 1) +
        MonoidAlgebra.single (FreeMonoid.of b) 1 *
          satohShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
            (MonoidAlgebra.single v 1) :=
  hoffmanShuffle_of_mul_single a b u v
/-- Commutativity of Satoh's shuffle product on $\mathfrak{H}$. -/
theorem satohShuffle_comm (f g : HoffmanAlgebra) : satohShuffle f g = satohShuffle g f :=
  hoffmanShuffle_comm f g
/-- Associativity of Satoh's shuffle product on $\mathfrak{H}$. -/
theorem satohShuffle_assoc (f g h : HoffmanAlgebra) :
    satohShuffle (satohShuffle f g) h = satohShuffle f (satohShuffle g h) :=
  hoffmanShuffle_assoc f g h

private lemma listShuffle_reverse_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  have hconcat (x y : List HoffmanLetter) (c d : HoffmanLetter) :
      List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
        ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
          (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
    induction x generalizing y with
    | nil =>
      induction y with
      | nil =>
        simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
          listShuffle_nil_right, List.map_singleton, List.cons_append]
        exact List.Perm.swap [d, c] [c, d] []
      | cons e y ihy =>
        have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_left, List.map_singleton] at h1 ⊢
        rw [h1]; simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
          ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      | cons f y ihy =>
        have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]; simp only [← Multiset.coe_add]; abel
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (hconcat u v a b).map List.reverse
      have hA := (ihu (v ++ [b])).map (a :: ·)
      have hB := ihv.map (b :: ·)
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 hA hB ⊢
      rw [listShuffle_cons_cons]; exact h1.trans (hA.append hB)

/-- Word reversal intertwines `satohShuffle` with `MultipleZeta.hoffmanShuffle`. -/
theorem algRev_satohShuffle (f g : HoffmanAlgebra) :
    algRev (satohShuffle f g) = hoffmanShuffle (algRev f) (algRev g) :=
  bilinear_conj_word_list algRev_single hoffmanShuffle_single hoffmanShuffle_single
    (fun u v ↦ by
      rw [wordShuffle_def, wordShuffle_def]
      have h1 := (listShuffle_reverse_perm u.toList v.toList).map FreeMonoid.ofList
      simpa only [wordRevList, FreeMonoid.toList_ofList, List.map_map, Function.comp_def] using h1)
    f g

/-- Closure of `SatohOne` under `satohShuffle`. -/
theorem satohShuffle_mem_satohOne {f g : HoffmanAlgebra}
    (hf : f ∈ SatohOne) (hg : g ∈ SatohOne) : satohShuffle f g ∈ SatohOne := by
  rw [← algRev_mem_hoffmanOne_iff, algRev_satohShuffle]
  exact hoffmanShuffle_mem_hoffmanOne
    (algRev_mem_hoffmanOne_iff.mpr hf) (algRev_mem_hoffmanOne_iff.mpr hg)

/-- Closure of `SatohZero` under `satohShuffle`. -/
theorem satohShuffle_mem_satohZero {f g : HoffmanAlgebra}
    (hf : f ∈ SatohZero) (hg : g ∈ SatohZero) : satohShuffle f g ∈ SatohZero := by
  rw [← algRev_mem_hoffmanZero_iff, algRev_satohShuffle]
  exact hoffmanShuffle_mem_hoffmanZero
    (algRev_mem_hoffmanZero_iff.mpr hf) (algRev_mem_hoffmanZero_iff.mpr hg)

end SatohProducts

/-! ### Section 3: MZV Evaluation, Stuffle/Shuffle Homomorphisms, $\tau$, and Double Shuffle -/

section ZetaTauAndDoubleShuffle

/-- Satoh's $\mathbb{Q}$-linear MZV evaluation map $\zeta : \mathfrak{H} \to \mathbb{R}$, sending
$1 \mapsto 1$ and $z_{k_1} \cdots z_{k_r} \mapsto \zeta(k_1, \dots, k_r)$ for admissible indices. -/
noncomputable def satohZeta : HoffmanAlgebra →ₗ[ℚ] ℝ := (hoffmanEval mzv).comp algRev
theorem satohZeta_eq_hoffmanEval_mzv_algRev (f : HoffmanAlgebra) :
    satohZeta f = hoffmanEval mzv (algRev f) := by rfl
@[simp, grind =] theorem satohZeta_one : satohZeta 1 = 1 := by
  rw [satohZeta_eq_hoffmanEval_mzv_algRev, algRev_one, hoffmanEval_one, mzv_nil]
/-- Evaluation of `satohZeta` on $z_{k_1} \cdots z_{k_r}$ yields `multipleZeta [k_1, ..., k_r]`. -/
theorem satohZeta_wordOfIndex {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    satohZeta (MonoidAlgebra.single (satohWordOfIndex k) 1) = multipleZeta k := by
  rw [satohZeta_eq_hoffmanEval_mzv_algRev, algRev_single, wordRevList_satohWordOfIndex,
    hoffmanEval_wordOfIndex mzv fun c hc ↦ hk c (List.mem_reverse.mp hc),
    mzv_def, List.reverse_reverse]
/-- Multiplicativity of $\zeta$ on $\mathfrak{H}^0$ with respect to Satoh's stuffle product:
$\zeta(v) \zeta(w) = \zeta(v \ast w)$. -/
theorem satohZeta_stuffle {v w : HoffmanAlgebra} (hv : v ∈ SatohZero) (hw : w ∈ SatohZero) :
    satohZeta v * satohZeta w = satohZeta (satohStuffle v w) := by
  rw [satohZeta_eq_hoffmanEval_mzv_algRev, satohZeta_eq_hoffmanEval_mzv_algRev,
    satohZeta_eq_hoffmanEval_mzv_algRev, algRev_satohStuffle,
    hoffmanEval_mzv_stuffle (algRev_mem_hoffmanZero_iff.mpr hv) (algRev_mem_hoffmanZero_iff.mpr hw)]
/-- Multiplicativity of $\zeta$ on $\mathfrak{H}^0$ with respect to Satoh's shuffle product:
$\zeta(v) \zeta(w) = \zeta(v \shuffle w)$. -/
theorem satohZeta_shuffle {v w : HoffmanAlgebra} (hv : v ∈ SatohZero) (hw : w ∈ SatohZero) :
    satohZeta v * satohZeta w = satohZeta (satohShuffle v w) := by
  rw [satohZeta_eq_hoffmanEval_mzv_algRev, satohZeta_eq_hoffmanEval_mzv_algRev,
    satohZeta_eq_hoffmanEval_mzv_algRev, algRev_satohShuffle,
    hoffmanEval_mzv_shuffle (algRev_mem_hoffmanZero_iff.mpr hv) (algRev_mem_hoffmanZero_iff.mpr hw)]

/-- Exchange of the letters $x \leftrightarrow y$. -/
def swapLetter : HoffmanLetter → HoffmanLetter
  | .x => .y
  | .y => .x
private lemma swapLetter_involutive (a : HoffmanLetter) : swapLetter (swapLetter a) = a := by
  cases a <;> rfl
/-- Word-level duality anti-involution sending $w \mapsto \overline{w}^{\mathrm{rev}}$. -/
def tauWord (w : HoffmanWord) : HoffmanWord :=
  FreeMonoid.ofList ((w.toList.map swapLetter).reverse)
@[simp] lemma tauWord_one : tauWord 1 = 1 := by rfl
@[simp] lemma tauWord_involutive (w : HoffmanWord) : tauWord (tauWord w) = w := by
  apply FreeMonoid.ext
  simp [tauWord, List.map_map, Function.comp_def, swapLetter_involutive, List.map_id']
lemma tauWord_mul (u v : HoffmanWord) : tauWord (u * v) = tauWord v * tauWord u := by
  apply FreeMonoid.ext; simp [tauWord, FreeMonoid.toList_mul]
lemma isSatohZeroWord_tauWord {w : HoffmanWord} (hw : IsSatohZeroWord w) :
    IsSatohZeroWord (tauWord w) := by
  rcases hw with rfl | ⟨hx, hy⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [tauWord, FreeMonoid.toList_ofList, List.head?_reverse, List.getLast?_map]
      rw [hy]; rfl
    · simp only [tauWord, FreeMonoid.toList_ofList, List.getLast?_reverse, List.head?_map]
      rw [hx]; rfl

/-- Satoh's $\mathbb{Q}$-linear anti-automorphism $\tau : \mathfrak{H} \to \mathfrak{H}$
sending $x \mapsto y$, $y \mapsto x$, and $1 \mapsto 1$. -/
noncomputable def satohTau : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (tauWord w) 1
@[simp, grind =] lemma satohTau_single (w : HoffmanWord) (c : ℚ) :
    satohTau (MonoidAlgebra.single w c) = MonoidAlgebra.single (tauWord w) c := by
  rw [satohTau, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
@[simp] lemma satohTau_one : satohTau 1 = 1 := by
  change satohTau (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1; simp
@[simp] lemma satohTau_satohX : satohTau satohX = satohY := by
  rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, satohTau_single]; rfl
@[simp] lemma satohTau_satohY : satohTau satohY = satohX := by
  rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, satohTau_single]; rfl
/-- $\tau$ is an involution on $\mathfrak{H}$: $\tau(\tau(w)) = w$. -/
@[simp, grind =] theorem satohTau_involutive (w : HoffmanAlgebra) : satohTau (satohTau w) = w := by
  have hlin : satohTau.comp satohTau = LinearMap.id := by ext u; simp [satohTau_single]
  exact LinearMap.congr_fun hlin w
/-- $\tau$ is an anti-homomorphism for concatenation: $\tau(uv) = \tau(v)\tau(u)$. -/
theorem satohTau_mul (u v : HoffmanAlgebra) : satohTau (u * v) = satohTau v * satohTau u :=
  anti_mul_of_word satohTau_single tauWord_mul u v
/-- $\tau$ preserves the admissible submodule $\mathfrak{H}^0$. -/
theorem satohTau_mem_satohZero {w : HoffmanAlgebra} (hw : w ∈ SatohZero) :
    satohTau w ∈ SatohZero := by
  rw [← MonoidAlgebra.sum_coeff_single w, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun u hu ↦ ?_; rw [satohTau_single]
  exact single_mem_satohZero
    (isSatohZeroWord_tauWord (mem_satohZero_iff.mp hw u (Finsupp.mem_support_iff.mp hu))) _

private noncomputable def algSwap : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (FreeMonoid.ofList (w.toList.map swapLetter)) 1
private lemma algSwap_single (w : HoffmanWord) (c : ℚ) :
    algSwap (MonoidAlgebra.single w c) =
      MonoidAlgebra.single (FreeMonoid.ofList (w.toList.map swapLetter)) c := by
  rw [algSwap, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
private lemma satohTau_eq_algRev_algSwap (w : HoffmanAlgebra) :
    satohTau w = algRev (algSwap w) := by
  have hlin : satohTau = algRev.comp algSwap := by
    ext u; simp [satohTau_single, algSwap_single, algRev_single, tauWord, wordRevList]
  exact LinearMap.congr_fun hlin w
private lemma algSwap_satohShuffle (w v : HoffmanAlgebra) :
    algSwap (satohShuffle w v) = satohShuffle (algSwap w) (algSwap v) := by
  have hmap_sh (u₁ u₂ : List HoffmanLetter) :
      (listShuffle u₁ u₂).map (List.map swapLetter) =
        listShuffle (u₁.map swapLetter) (u₂.map swapLetter) := by
    induction u₁ generalizing u₂ with
    | nil => simp
    | cons a u₁ ih₁ =>
      induction u₂ with
      | nil => simp
      | cons b u₂ ih₂ =>
        simp only [List.map_cons, listShuffle_cons_cons, List.map_append, List.map_map]
        have h1 : (List.map swapLetter ∘ fun x ↦ a :: x) =
            (fun x ↦ swapLetter a :: x) ∘ List.map swapLetter := rfl
        have h2 : (List.map swapLetter ∘ fun x ↦ b :: x) =
            (fun x ↦ swapLetter b :: x) ∘ List.map swapLetter := rfl
        rw [h1, h2, ← List.map_map, ← List.map_map, ih₁ (b :: u₂), List.map_cons, ih₂,
          List.map_cons]
  exact bilinear_conj_word_list algSwap_single hoffmanShuffle_single hoffmanShuffle_single
    (fun u v ↦ by
      simp only [wordShuffle_def, List.map_map, Function.comp_def, ← hmap_sh]
      exact List.Perm.refl _) w v
/-- $\tau$ is an automorphism with respect to Satoh's shuffle product:
$\tau(w \shuffle v) = \tau(w) \shuffle \tau(v)$. -/
theorem satohTau_satohShuffle (w v : HoffmanAlgebra) :
    satohTau (satohShuffle w v) = satohShuffle (satohTau w) (satohTau v) := by
  rw [satohTau_eq_algRev_algSwap, algSwap_satohShuffle, algRev_satohShuffle,
    ← satohTau_eq_algRev_algSwap, ← satohTau_eq_algRev_algSwap]; rfl
/-- Shuffle invariance under conjugation by $\tau$:
$\tau(\tau(w) \shuffle \tau(v)) = w \shuffle v$. -/
theorem satohShuffle_satohTau (w v : HoffmanAlgebra) :
    satohTau (satohShuffle (satohTau w) (satohTau v)) = satohShuffle w v := by
  rw [← satohTau_satohShuffle, satohTau_involutive]

/-- Finite double shuffle element $\mathrm{ds}(w, v) = w \shuffle v - w \ast v$. -/
noncomputable def finiteDoubleShuffle (w v : HoffmanAlgebra) : HoffmanAlgebra :=
  satohShuffle w v - satohStuffle w v
lemma finiteDoubleShuffle_def (w v : HoffmanAlgebra) :
    finiteDoubleShuffle w v = satohShuffle w v - satohStuffle w v := by rfl
/-- Every finite double shuffle element $\mathrm{ds}(w, v)$ ($w, v \in \mathfrak{H}^0$) lies in
$\ker \zeta$. -/
theorem satohZeta_finiteDoubleShuffle {w v : HoffmanAlgebra}
    (hw : w ∈ SatohZero) (hv : v ∈ SatohZero) :
    satohZeta (finiteDoubleShuffle w v) = 0 := by
  rw [finiteDoubleShuffle_def, map_sub, ← satohZeta_shuffle hw hv,
    ← satohZeta_stuffle hw hv, sub_self]

private lemma satohZ_single (k : ℕ) :
    satohZ k = MonoidAlgebra.single (satohWordOfIndex [k]) 1 := by
  rw [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, MonoidAlgebra.single_pow,
    one_pow, MonoidAlgebra.single_mul_single, one_mul, satohWordOfIndex_cons,
    satohWordOfIndex_nil, mul_one]
private lemma satohZ_mul_satohZ (a b : ℕ) :
    satohZ a * satohZ b = MonoidAlgebra.single (satohWordOfIndex [a, b]) 1 := by
  rw [satohZ_single a, satohZ_single b, MonoidAlgebra.single_mul_single, one_mul]
  simp [satohWordOfIndex_cons, mul_assoc]
private lemma satohZ_two_mem_satohZero : satohZ 2 ∈ SatohZero :=
  satohZ_single 2 ▸ single_mem_satohZero (Or.inr ⟨by simp [satohWordOfIndex_cons],
    by simp [satohWordOfIndex_cons]⟩) 1
private lemma satohZ_three_mem_satohZero : satohZ 3 ∈ SatohZero :=
  satohZ_single 3 ▸ single_mem_satohZero (Or.inr ⟨by simp [satohWordOfIndex_cons, pow_two],
    by simp [satohWordOfIndex_cons, pow_two]⟩) 1

/-- Explicit shuffle product $z_2 \shuffle z_3 = z_2 z_3 + 3 z_3 z_2 + 6 z_4 z_1$. -/
theorem satohShuffle_satohZ_two_three :
    satohShuffle (satohZ 2) (satohZ 3) =
      satohZ 2 * satohZ 3 + (3 : ℚ) • (satohZ 3 * satohZ 2) + (6 : ℚ) • (satohZ 4 * satohZ 1) := by
  rw [satohZ_mul_satohZ 2 3, satohZ_mul_satohZ 3 2, satohZ_mul_satohZ 4 1,
    satohZ_single 2, satohZ_single 3, satohShuffle_def, hoffmanShuffle_single,
    mul_one, one_smul, wordShuffle_def]
  have hw2 : (satohWordOfIndex [2]).toList = [.x, .y] := by simp [satohWordOfIndex_cons]
  have hw3 : (satohWordOfIndex [3]).toList = [.x, .x, .y] := by
    simp [satohWordOfIndex_cons, pow_two]
  rw [hw2, hw3]; ext w
  simp [satohWordOfIndex_cons, FreeMonoid.ofList_cons, pow_succ, mul_assoc, Finsupp.single_apply]
  split_ifs <;> ring

/-- Explicit stuffle product $z_2 \ast z_3 = z_2 z_3 + z_3 z_2 + z_5$. -/
theorem satohStuffle_satohZ_two_three :
    satohStuffle (satohZ 2) (satohZ 3) =
      satohZ 2 * satohZ 3 + satohZ 3 * satohZ 2 + satohZ 5 := by
  have h2 : satohZ 2 = MonoidAlgebra.single (satohPosIndexEquiv [2]).1 1 := satohZ_single 2
  have h3 : satohZ 3 = MonoidAlgebra.single (satohPosIndexEquiv [3]).1 1 := satohZ_single 3
  have h1 : MonoidAlgebra.single (satohPosIndexEquiv []).1 (1 : ℚ) = 1 := rfl
  rw [h2, h3, satohStuffle_posIndex_cons_cons 2 3 [] [], h1, ← h2, ← h3,
    satohStuffle_one_left (satohZero_le_satohOne satohZ_three_mem_satohZero),
    satohStuffle_one_right (satohZero_le_satohOne satohZ_two_mem_satohZero),
    satohStuffle_one_left one_mem_satohOne]
  simp only [PNat.val_ofNat, PNat.add_coe, mul_one]

/-- Classical stuffle relation $\zeta(2)\zeta(3) = \zeta(2, 3) + \zeta(3, 2) + \zeta(5)$. -/
theorem multipleZeta_two_mul_three_stuffle :
    multipleZeta [2] * multipleZeta [3] =
      multipleZeta [2, 3] + multipleZeta [3, 2] + multipleZeta [5] := by
  have h := satohZeta_stuffle satohZ_two_mem_satohZero satohZ_three_mem_satohZero
  rw [satohStuffle_satohZ_two_three, map_add, map_add, satohZ_mul_satohZ 2 3,
    satohZ_mul_satohZ 3 2, satohZ_single 2, satohZ_single 3, satohZ_single 5,
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp),
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp),
    satohZeta_wordOfIndex (by simp)] at h
  exact h

/-- Classical shuffle relation
$\zeta(2)\zeta(3) = 3\zeta(3, 2) + 6\zeta(4, 1) + \zeta(2, 3)$. -/
theorem multipleZeta_two_mul_three_shuffle :
    multipleZeta [2] * multipleZeta [3] =
      3 * multipleZeta [3, 2] + 6 * multipleZeta [4, 1] + multipleZeta [2, 3] := by
  have h := satohZeta_shuffle satohZ_two_mem_satohZero satohZ_three_mem_satohZero
  rw [satohShuffle_satohZ_two_three, map_add, map_add, map_smul, map_smul,
    satohZ_mul_satohZ 2 3, satohZ_mul_satohZ 3 2, satohZ_mul_satohZ 4 1,
    satohZ_single 2, satohZ_single 3,
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp),
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp),
    satohZeta_wordOfIndex (by simp)] at h
  simp only [Rat.smul_def, Rat.cast_ofNat] at h
  linarith

/-- Explicit weight-$5$ finite double shuffle computation
$\mathrm{ds}(z_2, z_3) = 2 z_3 z_2 + 6 z_4 z_1 - z_5$. -/
theorem finiteDoubleShuffle_satohZ_two_three :
    finiteDoubleShuffle (satohZ 2) (satohZ 3) =
      (2 : ℚ) • (satohZ 3 * satohZ 2) + (6 : ℚ) • (satohZ 4 * satohZ 1) - satohZ 5 := by
  rw [finiteDoubleShuffle_def, satohShuffle_satohZ_two_three, satohStuffle_satohZ_two_three]; module

/-- Classical weight-$5$ MZV relation $2\zeta(3, 2) + 6\zeta(4, 1) - \zeta(5) = 0$. -/
theorem multipleZeta_example_three_two_four_one_five :
    2 * multipleZeta [3, 2] + 6 * multipleZeta [4, 1] - multipleZeta [5] = 0 := by
  have hds := satohZeta_finiteDoubleShuffle satohZ_two_mem_satohZero satohZ_three_mem_satohZero
  rw [finiteDoubleShuffle_satohZ_two_three, map_sub, map_add, map_smul, map_smul,
    satohZ_mul_satohZ 3 2, satohZ_mul_satohZ 4 1, satohZ_single 5,
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp),
    satohZeta_wordOfIndex (by simp)] at hds
  simpa [Rat.smul_def] using hds

end ZetaTauAndDoubleShuffle
end Papers.arxiv_2303_12386
