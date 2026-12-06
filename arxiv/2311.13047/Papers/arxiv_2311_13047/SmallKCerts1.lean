module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
import Mathlib.Tactic
import Papers.arxiv_2311_13047.SmallKCore

/-!
# Certified 5D LLL Bounds ($n \le 620$) for $3 \le k \le 14$

Verifies 5-dimensional inhomogeneous LLL certificates for $3 \le k \le 14$ using
`checkFiveDCert` and `smallK_le_620_of_fiveDCert` from `SmallKCore.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def cert3 : FiveDCert where
  k := 3; b := 435; Q := 453; N := 276
  uLo := (0x524901a4c747e771f70fbab42deef7b17b0dbf810d91060e7 * radix256 +
    0x9eeabbcd3fe3939e11fe1ff510943f2e888093fdda3754c2b522ed68d616e32e)
  uHi := (0x524901a4c747e771f70fbab42deef7b17b0dbf810d91060e7 * radix256 +
    0x9eeabbcd3fe3939e11fe1ff510943f2e888093fdda3754c2b522ed68d616e333)
  w0 := ((0x85e0a812aaf3a7eae29449e * radix256 +
     0x7072f76c3fc3453a540e755c196b67a038908a7a9d4606cec7353c01cbb8dc2d) : ℤ)
  w1 := ((0xd430e01aba3e766d180102a * radix256 +
     0x3b1362c6f7c588e64e55820f741196a2eda38a669c39c5cf00697dbe9b77fd3c) : ℤ)
  w2 := ((0x136daa4e363b3fce77411667 * radix256 +
     0xe7dfea7108b6ab5b75478e304bce0f44eef447368b4b72334d128b41d3f1b80a) : ℤ)
  w3 := ((0x177d782d1e29e7ec69fb1ba9 * radix256 +
     0xcef02c1935639bb1558586b91a8593ce5532933dce967ab27fa24437bffbd5c1) : ℤ)
  w4 := ((0x75b2aef020ce39d5cf874ce * radix256 +
     0xc2ea4503ccc46335a8f379e131c342f7928578107e1b17af665b3fa8b4648d3f) : ℤ)
  q := -((0x617abad112de9b7fe4f0f09 * radix256 +
      0x22e367b242fc5a2e8abd4b1ae6de2a2c71da8ceffa5095b823d4733741a53475) : ℤ)
  nUb := 0x232890b0efea7afa07931

private lemma cert3_ok : checkFiveDCert cert3 = true := by decide +kernel

private theorem smallK_3_le_620 {n : ℕ} (hn : 3 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 3 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (3 : ℝ) ^ 7 * Real.log 3 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert3 cert3_ok hn hp hn_ub

private def cert4 : FiveDCert where
  k := 4; b := 450; Q := 468; N := 189
  uLo := (0x128b4c6249a5874042caa10f35a4549b377684695984afd35d147 * radix256 +
    0xff143da42671142dbdba98282d4006fb6387ac02c89b62f384a7890de7d3d22f)
  uHi := (0x128b4c6249a5874042caa10f35a4549b377684695984afd35d147 * radix256 +
    0xff143da42671142dbdba98282d4006fb6387ac02c89b62f384a7890de7d3d234)
  w0 := ((0x2fdda999683669e64121d0ce4e * radix256 +
     0x12f6d3d9ce94e73298c1baea796555b51bf9fbc5a2da675c7bc1a5f7cdd4ef5e) : ℤ)
  w1 := ((0x4bdd98763f970807590d9f0840 * radix256 +
     0x7e029aa2470391577d66dd6c6310c85fe72da202f48bea62705f24232248226d) : ℤ)
  w2 := ((0x6f241f8b294997b681aa9b0045 * radix256 +
     0x4b8141a7ea30dd7fee85ba6cc594853677e8ea4e24b54ae853bd110e2567ec7d) : ℤ)
  w3 := ((0x866061359d5553779e32102ce1 * radix256 +
     0x59c713ed18bc6e6122c29176d01e039d31b2e2d51d02c1e397fbad11f45f2940) : ℤ)
  w4 := ((0x2d517d24c29c2b0bcdec127919 * radix256 +
     0xdd85a6ed3d96bbae96f4495b45f8d5c2568a5acf6fc86483e4e019fd599950f9) : ℤ)
  q := -((0x212f7a31c42b5ce6cf9e51125e * radix256 +
      0x28ed62649e70bb67916b8cecaa93bc2a1bf9c348b058ff31cb3ec0920a2aba0d) : ℤ)
  nUb := 0x24d00d40a33101a0192e00

private lemma cert4_ok : checkFiveDCert cert4 = true := by decide +kernel

private theorem smallK_4_le_620 {n : ℕ} (hn : 4 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 4 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (4 : ℝ) ^ 7 * Real.log 4 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert4 cert4_ok hn hp hn_ub

private def cert5 : FiveDCert where
  k := 5; b := 460; Q := 478; N := 145
  uLo := (0x22de7727ea4322f6cbbc9d5705275791fa30ad682b8620c6d4edd80 * radix256 +
    0x595eea49abd78c230d9513cfff5e002dd6db837a76e7e0b27e4ce0c4d1234ed2)
  uHi := (0x22de7727ea4322f6cbbc9d5705275791fa30ad682b8620c6d4edd80 * radix256 +
    0x595eea49abd78c230d9513cfff5e002dd6db837a76e7e0b27e4ce0c4d1234ed7)
  w0 := ((0xb34b1807301766f75d330fb18eb7 * radix256 +
     0x8205ae5032d6c95b8066660b347ccad6898e3c2601831c6947bde3b9ba0aebbf) : ℤ)
  w1 := ((0x11c2c57b3a1030c402d3246e3407a * radix256 +
     0xf94eeded97de1ba9fdbed31a99359338580600c051b9f5c47b2300781094ba75) : ℤ)
  w2 := ((0x1a04e654398292b0b7b21bd82a135 * radix256 +
     0x5bac2bade472acd9a16c202762eee4ade99d4c1369d98fb0fe594d65c4bc8fdb) : ℤ)
  w3 := ((0x1f7570c0c72d937e0066d9ed4e74c * radix256 +
     0x546e41f97cd1fb35693bf6cdae6b0b27b48b5f95aeb4c75c2d3350d0644a6d8b) : ℤ)
  w4 := ((0xaed9f59061b7114fa2bce8853d83 * radix256 +
     0xcfcd6b3ab364c15b1a2f9230b4d1c9f518922e8c12af0c7f66f6b5394a7ad41) : ℤ)
  q := -((0x75da1f256d8fbe252c7cd4a38464 * radix256 +
      0x6d9f25a2a638062e300695ac318db37f8cda1622ddc7b00435c9afa6b0b0c2cf) : ℤ)
  nUb := 0xf510b7b779a2f678b0d135

private lemma cert5_ok : checkFiveDCert cert5 = true := by decide +kernel

private theorem smallK_5_le_620 {n : ℕ} (hn : 5 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 5 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (5 : ℝ) ^ 7 * Real.log 5 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert5 cert5_ok hn hp hn_ub

private def cert6 : FiveDCert where
  k := 6; b := 475; Q := 493; N := 119
  uLo := (0x867d45d2bf1e0d9d6c1cc1e1477ce235c2d0ba54f8efeb8c891f4dfef9 * radix256 +
    0xf60c8e0384eeebd7aa13ed2a9ed66f6c5d3aa763d21db4910f3a9d2a3240736b)
  uHi := (0x867d45d2bf1e0d9d6c1cc1e1477ce235c2d0ba54f8efeb8c891f4dfef9 * radix256 +
    0xf60c8e0384eeebd7aa13ed2a9ed66f6c5d3aa763d21db4910f3a9d2a32407370)
  w0 := -((0x4a6513c9a2f8c336ecf78d651bab67a * radix256 +
      0xf1c76f6529c7334ddaa078f6611131d1a84dbae7b67adc1a0fff501b2cbda44f) : ℤ)
  w1 := -((0x75e9bbbbf3c11c29c95d8e223e8d147 * radix256 +
      0x28bddf716abab61171c591dd19682d9f586c78d8ba071f877ca21b7cf8b2ecbb) : ℤ)
  w2 := -((0xacbd4ccf88087379e9a7b2d1f35d7b9 * radix256 +
      0x93db6dae9afc0c2726fdec4292f4b647c375edeb9bbfc1d65513f788bf9c556e) : ℤ)
  w3 := -((0xd0da4a9edadff73103fa4bffe787a10 * radix256 +
      0x9e64c1988ff2fd8c214c1234b27dd56d03a36ea77569be3b5768ece20f5534c8) : ℤ)
  w4 := -((0x49829b0c69ce93188925becbf5cd606 * radix256 +
      0x9af496f74a338cdca4f4aa0b6ce77235bead0631ed0285d878a377888d358671) : ℤ)
  q := ((0x2ee96987c930a0a715bf3b0f96c76cb * radix256 +
     0x1b0d4b4cb15c5319ce7d9ffc5ead1cca1690c7126c0c25b5796d5a52b24acfa) : ℤ)
  nUb := 0x4a1a032a1d14b6672e7e324

private lemma cert6_ok : checkFiveDCert cert6 = true := by decide +kernel

private theorem smallK_6_le_620 {n : ℕ} (hn : 6 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 6 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (6 : ℝ) ^ 7 * Real.log 6 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert6 cert6_ok hn hp hn_ub

private def cert7 : FiveDCert where
  k := 7; b := 485; Q := 503; N := 101
  uLo := (0x107513463a496c3f23f575d17a3745ba510350274f2b4c70f918adec2ac4d * radix256 +
    0xda7c518f3f4ddf56f6398ad27aa4e9d8d5e042118a3605ba65901be95f1df12c)
  uHi := (0x107513463a496c3f23f575d17a3745ba510350274f2b4c70f918adec2ac4d * radix256 +
    0xda7c518f3f4ddf56f6398ad27aa4e9d8d5e042118a3605ba65901be95f1df131)
  w0 := ((0x2bacc9aea739b5708202eb44d9cf8789a * radix256 +
     0xbf4a431af52e650f662b9c1dfc86de48fe9f2b2d8ca30cbcd948f5f23eb9a139) : ℤ)
  w1 := ((0x4539212202775f845a4691ff94e0e8bc3 * radix256 +
     0xec64af724a7600a4d9442283258c186391716bed868e293d5158639c9a034638) : ℤ)
  w2 := ((0x6568fc40e393ea6b8f16aca54ad8acb69 * radix256 +
     0x588f4d925bfff1fac7b54b94c2ddeb3f20d81d41930d231196dfd1ce8807f03d) : ℤ)
  w3 := ((0x7a9c7091a6ab470dd7c1aced026b1cb31 * radix256 +
     0xc37ee9255137ba7ed68e245837005b1bc385cd099174dbf9550f4f259b1c293a) : ℤ)
  w4 := ((0x2b6bd8bd5122cc08df72fe1fed06fbf42 * radix256 +
     0x88d7a0dd09cb66dc42bc2c6c2a4f636d0308ab92ee8c7cf27721b0f304636893) : ℤ)
  q := -((0x1ac28d19d37a8170988c4794b009c0ff0 * radix256 +
      0x71f86c5ef513b09e9c4d116f52a4b9508cd158166b670aec3408371121066d5b) : ℤ)
  nUb := 0x11e67b6e906615d70d4eddc9

private lemma cert7_ok : checkFiveDCert cert7 = true := by decide +kernel

private theorem smallK_7_le_620 {n : ℕ} (hn : 7 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 7 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (7 : ℝ) ^ 7 * Real.log 7 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert7 cert7_ok hn hp hn_ub

private def cert8 : FiveDCert where
  k := 8; b := 490; Q := 508; N := 87
  uLo := (0x10419c13d76f539f57b064cb3d1ea21ee3b589a7e5fd2e50a6a0365ae20f4d * radix256 +
    0xe8ae25d3b5dfbbfa37a85d9d529ff2eaffe951e989920d2482e7bb93a201e4e7)
  uHi := (0x10419c13d76f539f57b064cb3d1ea21ee3b589a7e5fd2e50a6a0365ae20f4d * radix256 +
    0xe8ae25d3b5dfbbfa37a85d9d529ff2eaffe951e989920d2482e7bb93a201e4ec)
  w0 := ((0xffab6dc74fdceb9f5ceb9be3124ea7c30 * radix256 +
     0xc77b1fa0afc85388cfaadca6013342468221b0f49f85dc1bb1f30e5014298a0b) : ℤ)
  w1 := ((0x1953a0f6ff8a96b540fc2eed770c753feb * radix256 +
     0xf2111eef83c85aba13e374d8aee100758075670b5d28ebda20cba7b26f7b4e11) : ℤ)
  w2 := ((0x251a582ed4e608afd844d4ea9f72cf0629 * radix256 +
     0xa5e318a0086c01fa6784d38a6a446f820dcc869d27b24c338369ed82a9fdcd54) : ℤ)
  w3 := ((0x2cdc1640f70478cb75537940ccc9859fd9 * radix256 +
     0xeb3042bf8561e7683f54748636b9d64c3e1fa7534d462a5ccb057c9b3682a467) : ℤ)
  w4 := ((0xfeefdca2177ac4b8fe1f2ae87d9660f8c * radix256 +
     0x8f0dc8661b945310c59e3fd01e791d07ee406f1abb95dbba79116a91badd265e) : ℤ)
  q := -((0x99c29eddba66870742d1de5565c77f5f3 * radix256 +
      0xa2ce9315c6cb71b0596da053cdee85631002bb69666b576bf4eee904becfae58) : ℤ)
  nUb := 0x3a89d59b9836df05977f0000

private lemma cert8_ok : checkFiveDCert cert8 = true := by decide +kernel

private theorem smallK_8_le_620 {n : ℕ} (hn : 8 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 8 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (8 : ℝ) ^ 7 * Real.log 8 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert8 cert8_ok hn hp hn_ub

private def cert9 : FiveDCert where
  k := 9; b := 500; Q := 518; N := 77
  uLo := (0x20490031dfa06ba55adb90975c55536a974e025ce031ca32f2001edaa1533e17 * radix256 +
    0x5e8a69fa48c2c4ec2803868a504d152e3892f8972ea227710a118bff169cebcd)
  uHi := (0x20490031dfa06ba55adb90975c55536a974e025ce031ca32f2001edaa1533e17 * radix256 +
    0x5e8a69fa48c2c4ec2803868a504d152e3892f8972ea227710a118bff169cebd2)
  w0 := ((0x2c39bc6b5206d66559aad015187a86741a88 * radix256 +
     0x767371ef27de28a65fb9630875450b4e3f62168bca873b9089d10307a0177ed4) : ℤ)
  w1 := ((0x461886eafac1dbf7d92c672bdb2be5df053a * radix256 +
     0xe42262ec504214f4493746937f189bd192d51e92e715f9e846b24347ef6ef5f3) : ℤ)
  w2 := ((0x66b041c6329b2fbeab3bfbe98eb92aa9bbb5 * radix256 +
     0xc805c7cae67d237818f59ab662128851a542f50f2a9531cdc5c30688b0ac11c2) : ℤ)
  w3 := ((0x7c28219e4355e266d4bab184c9650eadb400 * radix256 +
     0x3bbc8b2a90fb9683756093cbe00b52a26c7c8461e9be1193a48a7ab4eb06a47f) : ℤ)
  w4 := ((0x2c29a28bf1067ee7ba4352f3fd5156fcb75d * radix256 +
     0xb96256e302a030813a1ef2deefd89c4dcc00fb2c9bf0271612921974cc32c651) : ℤ)
  q := -((0x1a4ad4ab5c9b9c7d01672a6d67e89bbd619c * radix256 +
      0xf93216b7add3b15d1cb2257f79c6998fd3afaf9833f1419e7da740bc2819bda) : ℤ)
  nUb := 0x962dc60bc8cc144aff5a8ccf

private lemma cert9_ok : checkFiveDCert cert9 = true := by decide +kernel

private theorem smallK_9_le_620 {n : ℕ} (hn : 9 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 9 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (9 : ℝ) ^ 7 * Real.log 9 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert9 cert9_ok hn hp hn_ub

private def cert10 : FiveDCert where
  k := 10; b := 505; Q := 523; N := 69
  uLo := ((0x2 * radix256 +
    0x284e352e70d7f035cc0722e55a43097960f3b9b2680a613df691ea3e17fd7ba) * radix256 +
    0xb8c9689792e8ac23b3944b6970217f7e72161c2ce49293b95a7cebbe3eb05b70)
  uHi := ((0x2 * radix256 +
    0x284e352e70d7f035cc0722e55a43097960f3b9b2680a613df691ea3e17fd7ba) * radix256 +
    0xb8c9689792e8ac23b3944b6970217f7e72161c2ce49293b95a7cebbe3eb05b75)
  w0 := -((0x2778ced04c19102570fbb1d7f0bd06ca4eb29 * radix256 +
      0xfa3638e6923a771d7e61817f45d6445cc65f9eacc4e4e17167644c9a19f4ae14) : ℤ)
  w1 := -((0x3e8fbdd5da58741f438d047386da278c21fa1 * radix256 +
      0xd75e8e62235449ae1efa10c7ebd228a5d49c0e51f5a04556946878d2e1b7f203) : ℤ)
  w2 := -((0x5ba6a3249909ef91612a4314c7a6932489f47 * radix256 +
      0x6783dbb5447e1c7153f3dcad9111418cb0dddedf6ea2a9d890eb426955c31cb6) : ℤ)
  w3 := -((0x6ecfc8379e7a7d597071f37607768e23c603d * radix256 +
      0x9acdfe62a58dc4cfdabfe22115925d3b30a33e81159cc6ff7316e7ee89311aae) : ℤ)
  w4 := -((0x2771a721031cde352e995c543c6d467399cad * radix256 +
      0xc48e1adf6d8a69b63b81e88ab91c01951b9cb7009d5a0a06bdd85f6e66d0d923) : ℤ)
  q := ((0x174dfa7436bf83247529fa9127bd26ae75c48 * radix256 +
     0x26fc514916a8d5a876f3af3a7235b2908f3d10bfc51bc379e9efaf4ba36b632e) : ℤ)
  nUb := 0x15fa088b40b25394c5aacc044

private lemma cert10_ok : checkFiveDCert cert10 = true := by decide +kernel

private theorem smallK_10_le_620 {n : ℕ} (hn : 10 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 10 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (10 : ℝ) ^ 7 * Real.log 10 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert10 cert10_ok hn hp hn_ub

private def cert11 : FiveDCert where
  k := 11; b := 510; Q := 528; N := 62
  uLo := ((0x20 * radix256 +
    0x16177dcfacaf24db88ee67cdb0a9389a5cf17e04cfb1413aac83982a873708eb) * radix256 +
    0xd69c2d71579d30e04ca65ea5ca05532c321ea80ad9193ca115ee028bfccf0331)
  uHi := ((0x20 * radix256 +
    0x16177dcfacaf24db88ee67cdb0a9389a5cf17e04cfb1413aac83982a873708eb) * radix256 +
    0xd69c2d71579d30e04ca65ea5ca05532c321ea80ad9193ca115ee028bfccf0336)
  w0 := ((0x40b5bd303282fcea3354ea5d043c2904dab241 * radix256 +
     0x6a9fba7048594eb162bc3b1b24236b72b0269ed280f5c50da1719dd1ad4f8149) : ℤ)
  w1 := ((0x6690133c41658beb579fe5790ab41ea33b6325 * radix256 +
     0xd1b3b7a9fd838c00deeb1bcb6ecad17c3822a914de9b77e5a6e37044abee4961) : ℤ)
  w2 := ((0x9640747017de8272234aca34f8d7a03805871d * radix256 +
     0x76fa59b15dbe839d429dd46e8d524e80b6a6354598932e98e60f449045de0728) : ℤ)
  w3 := ((0xb5a9e8b1ff0341853540d6f5ae97cf5fe50c47 * radix256 +
     0xb58136307e4184a5e86de24feb5d978ee853c76a039d9937caf87cc945a7eea2) : ℤ)
  w4 := ((0x40afe3451995c436b7a0367542eba4bc35359c * radix256 +
     0x536cb0936298abf08328792f60be0a1b59bc6a1f563c1c58243eb3ee0bc35a8f) : ℤ)
  q := -((0x260d23cec929eec90a2b8852d944ff96a4b6ff * radix256 +
      0x3acf764821f2ce950fd1023cb90e3afe2a57f639390122cbc23de65877dda83e) : ℤ)
  nUb := 0x2fc364d464eeb932da7eb6246

private lemma cert11_ok : checkFiveDCert cert11 = true := by decide +kernel

private theorem smallK_11_le_620 {n : ℕ} (hn : 11 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 11 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (11 : ℝ) ^ 7 * Real.log 11 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert11 cert11_ok hn hp hn_ub

private def cert12 : FiveDCert where
  k := 12; b := 515; Q := 533; N := 57
  uLo := ((0x200 * radix256 +
    0xc06f4cca5ac39c381117fccb7438d57d85e21a33137e9b8187bdf9220f856d15) * radix256 +
    0x2a9df85d7cd1394778319cb5f437c1d2d8cbcbaa148c628e6db8fb2582d7d279)
  uHi := ((0x200 * radix256 +
    0xc06f4cca5ac39c381117fccb7438d57d85e21a33137e9b8187bdf9220f856d15) * radix256 +
    0x2a9df85d7cd1394778319cb5f437c1d2d8cbcbaa148c628e6db8fb2582d7d27e)
  w0 := -((0x1254c2286174dbcc284e1405b309667eebc6bda * radix256 +
      0x8045b2b1e748e8aaa1d05db03893aa566ac90c5d321bb89b1081df660a89287f) : ℤ)
  w1 := -((0x1d0dd89c4316c3306c061ebb41ae3e73b44c96f * radix256 +
      0xd00fa1ccda8a2d92df1503448ab4170888ead144ac5d9525b3f0abd28fc7768c) : ℤ)
  w2 := -((0x2a903f6534a75d012ab83de3d64641202355439 * radix256 +
      0xb4874bd56ea53670e7f916d41b03a7899c1c9a63a91ec4b989c3398f6ea2b193) : ℤ)
  w3 := -((0x33763d0c8c740fd49b8fdbc0d1d89f96b7dcc00 * radix256 +
      0xd1731d2b4fd57415243dab52f5b51b1c7222a420d88f87e317656e9db3cbecdd) : ℤ)
  w4 := -((0x1253ee43cad204d73e2b880605e17a8a2d18619 * radix256 +
      0x20133a7017a09b3aca43f2adde4bcf2e577712b0d8d400df980a6a4d097fc43f) : ℤ)
  q := ((0xac118bdefac7d35a4b88d33738a2d0512e14ae * radix256 +
     0x678541a38dc8c83ac48a83170877fe0f244fed40cfdbdcd3dd7e2f73e6b8697c) : ℤ)
  nUb := 0x6192ec8f57fe89e70304a0200

private lemma cert12_ok : checkFiveDCert cert12 = true := by decide +kernel

private theorem smallK_12_le_620 {n : ℕ} (hn : 12 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 12 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (12 : ℝ) ^ 7 * Real.log 12 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert12 cert12_ok hn hp hn_ub

private def cert13 : FiveDCert where
  k := 13; b := 520; Q := 538; N := 52
  uLo := ((0x2006 * radix256 +
    0x8208c217aa61c3086b2f7ba10165e859049e96c21174ee66ae62628ab67263e4) * radix256 +
    0xe5f8690b368516aa03fc88f8f6e9c07316e6d5079ca0dcc325b9013dee58221d)
  uHi := ((0x2006 * radix256 +
    0x8208c217aa61c3086b2f7ba10165e859049e96c21174ee66ae62628ab67263e4) * radix256 +
    0xe5f8690b368516aa03fc88f8f6e9c07316e6d5079ca0dcc325b9013dee582222)
  w0 := -((0x434e9e09e985b0d0ecad46d7fff9a2060d526385 * radix256 +
      0xdb64310a866a8de4e62515be2e266f2c8ae26d03722cec49386d82a6c2967128) : ℤ)
  w1 := -((0x6aade1e170a4533ff757f1e87cff61acac479045 * radix256 +
      0x2d26f44aff856c575c8e43e623b7c2b32d09b8abe0847187f24aa849f4fc2594) : ℤ)
  w2 := -((0x9c4841265407a59c4c2863db41190c4deab3fd71 * radix256 +
      0xba8ad7a41ee33306c66e213e4ec1a47f45a9a7cc7b46368e34a459c706fac501) : ℤ)
  w3 := -((0xbcf4755971229755d17dcfa7f986b83e7e845ffc * radix256 +
      0x19d1c7b37c099d8762478fc33e4dac4ef4f84bf2e213565cb6165de35c982eee) : ℤ)
  w4 := -((0x434d194dc65e5dd4c80df7f7e08649cd0281e8b7 * radix256 +
      0xfcb21311b6045aca978b72c3dea097b394258cede310d0a1abdeed02addd4c23) : ℤ)
  q := ((0x276f787b0e1562a8d5ce5e5c4292ab047629a0e7 * radix256 +
     0xadc9cbb856687d4d5c785ce2c95cf0e3458cce443c81d7857769766ac3c0dd8f) : ℤ)
  nUb := 0xbd29f5d8b39c09d722d887624

private lemma cert13_ok : checkFiveDCert cert13 = true := by decide +kernel

private theorem smallK_13_le_620 {n : ℕ} (hn : 13 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 13 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (13 : ℝ) ^ 7 * Real.log 13 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert13 cert13_ok hn hp hn_ub

private def cert14 : FiveDCert where
  k := 14; b := 525; Q := 543; N := 48
  uLo := ((0x20038 * radix256 +
    0x969e28a63ae5af031d07534188d145fc791fbb3d0850d015ff6bd80d17cdd35) * radix256 +
    0x94ed7d85a4d7edd37dc3791453eb893b3128e35b46e5ad0c5bec22aa995737be)
  uHi := ((0x20038 * radix256 +
    0x969e28a63ae5af031d07534188d145fc791fbb3d0850d015ff6bd80d17cdd35) * radix256 +
    0x94ed7d85a4d7edd37dc3791453eb893b3128e35b46e5ad0c5bec22aa995737c3)
  w0 := -((0x5685c4c7c2fafa98de0d505a38451543045368bf4 * radix256 +
      0x32ce7c973e7f1fc60b901c924dbc3ceeab11d0ab21b53ab32bcd32ccf0ea2de5) : ℤ)
  w1 := -((0x89228d80cc2c0e908a61e6ecb510cc1e435e09e8b * radix256 +
      0x1dc11444ac131aa65d1df52f7986e29711992e89d5c4df13383f8b52052d80b2) : ℤ)
  w2 := -((0xc8e62b90be946dc2ac434b64eca6d1f6d2a71ecac * radix256 +
      0x1044b888ad2b189a9806295f30343ccfdaa996d2b01754f374b6ec42c2355797) : ℤ)
  w3 := -((0xf2e643197075e107a341c2c71e041e1d4218e1cca * radix256 +
      0x8e1e94af7a9fc751351becbccae6698edc2b17c40df25fa3504e185c8362dbb9) : ℤ)
  w4 := -((0x5684cb04bd3cc011e8d75d3d702746798a36294fe * radix256 +
      0x1b45e825f2396eabf44ba35776f4211b30369bed3422a2b33a1e41ac35c9c899) : ℤ)
  q := ((0x32a82b66f212e8be5fe6a8e2a209d6ff960bff90f * radix256 +
     0xda43bdf4840563856b2886a7833a08b76d7f8e93ed6ae6e80b585017cb685745) : ℤ)
  nUb := 0x15ea1f6998c0a5097f808b677c

private lemma cert14_ok : checkFiveDCert cert14 = true := by decide +kernel

private theorem smallK_14_le_620 {n : ℕ} (hn : 14 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 14 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (14 : ℝ) ^ 7 * Real.log 14 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert14 cert14_ok hn hp hn_ub

/-- For $3 \le k \le 14$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_3_to_14_le_620 {k n : ℕ} (hk_lo : 3 ≤ k) (hk_hi : k ≤ 14) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 := by
  interval_cases k
  · exact smallK_3_le_620 hn hp hn_ub
  · exact smallK_4_le_620 hn hp hn_ub
  · exact smallK_5_le_620 hn hp hn_ub
  · exact smallK_6_le_620 hn hp hn_ub
  · exact smallK_7_le_620 hn hp hn_ub
  · exact smallK_8_le_620 hn hp hn_ub
  · exact smallK_9_le_620 hn hp hn_ub
  · exact smallK_10_le_620 hn hp hn_ub
  · exact smallK_11_le_620 hn hp hn_ub
  · exact smallK_12_le_620 hn hp hn_ub
  · exact smallK_13_le_620 hn hp hn_ub
  · exact smallK_14_le_620 hn hp hn_ub

end Papers.arxiv_2311_13047
