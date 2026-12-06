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
# Certified 5D LLL Bounds ($n \le 620$) for $15 \le k \le 36$

Verifies 5-dimensional inhomogeneous LLL certificates for $15 \le k \le 36$ using
`checkFiveDCert` and `smallK_le_620_of_fiveDCert` from `SmallKCore.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def cert15 : FiveDCert where
  k := 15; b := 530; Q := 548; N := 45
  uLo := ((0x2001e0 * radix256 +
    0x2b249e6b5e1552ca6375717c1e684bb24b30bde18611315cbb5ba95b7b2ca861) * radix256 +
    0x44bfab18e34e64806e8c6053954177cfb213fe9db038d8363dabdce0e05e8612)
  uHi := ((0x2001e0 * radix256 +
    0x2b249e6b5e1552ca6375717c1e684bb24b30bde18611315cbb5ba95b7b2ca861) * radix256 +
    0x44bfab18e34e64806e8c6053954177cfb213fe9db038d8363dabdce0e05e8617)
  w0 := ((0x1d60a91ac5d2578aa7764ff7b0121d3407cf803a68 * radix256 +
     0x682e79d448911a4c966e8004c457804f2eb3e8abf3e037c6119bbf145e2d952d) : ℤ)
  w1 := ((0x2e8ff708a7a2e578528fc6a6fce3e5a71050876228 * radix256 +
     0x5eff0b17d160cd635d0111e4184cacfc67ba9ae4d6f3c07290731dd88d393779) : ℤ)
  w2 := ((0x44366edcda610d1bbe4f9f3fe09e3d9808e34346f9 * radix256 +
     0x138280ff6cd495254112e7b10b899302e8481c4a329588da8540bae57c6a027f) : ℤ)
  w3 := ((0x527929d818dd4880ec588e0f7a5167c44a310eeeed * radix256 +
     0xc525f69971080c6650568e9c953fbf47188248c45be61c33168bde00f38a3f75) : ℤ)
  w4 := ((0x1d607eb62f9c3b017fa1ca7292db939c62260ab0d3 * radix256 +
     0xe1e316a1d08682d46dd4e3083449bc2b74b123583672aec40288329b8d5db2f5) : ℤ)
  q := -((0x113166fba87d0ac925550692d8ffb111ddf1926606 * radix256 +
      0xc30981cf9347a574f886de63c0f44a30c426fc6530aded8ae05c945a4a6a8fe5) : ℤ)
  nUb := 0x2711d64ce4cb3f415f68872400

private lemma cert15_ok : checkFiveDCert cert15 = true := by decide +kernel

private theorem smallK_15_le_620 {n : ℕ} (hn : 15 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 15 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (15 : ℝ) ^ 7 * Real.log 15 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert15 cert15_ok hn hp hn_ub

private def cert16 : FiveDCert where
  k := 16; b := 535; Q := 553; N := 42
  uLo := ((0x2001000 * radix256 +
    0xc40b2cb380784a1c368f9522e465a8dbb6606ade9ce5238a1f74ecb1fbba7f74) * radix256 +
    0xbc81c3234fe3204d31e5fc2d4fa6b059248de01d845b614a35019e78fa0fcaca)
  uHi := ((0x2001000 * radix256 +
    0xc40b2cb380784a1c368f9522e465a8dbb6606ade9ce5238a1f74ecb1fbba7f74) * radix256 +
    0xbc81c3234fe3204d31e5fc2d4fa6b059248de01d845b614a35019e78fa0fcacf)
  w0 := ((0x29cb09036e3193c3eb48c78af57f07e26f9bf4685c0 * radix256 +
     0x5d471bf6d1228cff7f69d52776eec1d0718b7596ac238b0f89e4afc1062eb7e3) : ℤ)
  w1 := ((0x423d91d14623869c5f1b3ca6eae7a40f2ee65a665a4 * radix256 +
     0xe49dac033099dc96f0dee4bec324698eab6acc40fe502035db0a903f523b44c3) : ℤ)
  w2 := ((0x610a63f3cfd920ed5a1bb8c0e786f21a901684160a5 * radix256 +
     0x52e09fb5fa075887ae9c7885fda555f06ca2bcf849940912e4c9654dffcdf877) : ℤ)
  w3 := ((0x7553fd39343f49b26ba190fbc7d49d782a57fdb1486 * radix256 +
     0xbec5bdd729a1674a014aee92d9a3d1fc0c36cef21fcf55cff152d11c4f49c102) : ℤ)
  w4 := ((0x29caeadcbc77587719fdae21902df142fcd8c889c2f * radix256 +
     0x98ccd1909540a4f83ee4e3123e04230553044e788a29aa191d9c297b8ec29a63) : ℤ)
  q := -((0x187424e69a803328eaac5254c9ad288bef544f0a544 * radix256 +
      0xac31df01b85bef14b34faeeb3efb16f7f5b8e13f9f4fb26a3f3ffec70352ae6d) : ℤ)
  nUb := 0x4351784458f44eda4473800000

private lemma cert16_ok : checkFiveDCert cert16 = true := by decide +kernel

private theorem smallK_16_le_620 {n : ℕ} (hn : 16 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 16 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (16 : ℝ) ^ 7 * Real.log 16 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert16 cert16_ok hn hp hn_ub

private def cert17 : FiveDCert where
  k := 17; b := 535; Q := 553; N := 39
  uLo := ((0x1000440 * radix256 +
    0x1ba0d5db1e0a70a8f6918f97f8d8889fdb770b7b65cbf350371932c6ef505254) * radix256 +
    0x16a80d78d0c4f5d9e3dab6c23458408fed21d1a24a901196d724e77c9722f5e5)
  uHi := ((0x1000440 * radix256 +
    0x1ba0d5db1e0a70a8f6918f97f8d8889fdb770b7b65cbf350371932c6ef505254) * radix256 +
    0x16a80d78d0c4f5d9e3dab6c23458408fed21d1a24a901196d724e77c9722f5ea)
  w0 := ((0x3c05f14ba22866a78fb0ba983ac7f812a81f0372ce3 * radix256 +
     0x8be77a7efca5dde11acfbf131f7e2c19ddae9171407003edeb67f9d16e8e1113) : ℤ)
  w1 := ((0x5f227157d324115cb61775da3ffad0b7ccfc33115c4 * radix256 +
     0xd699bdabd189fed0ef28df79915daa1f8a4b64a4ca15e21cd7dc7a5a59e6b772) : ℤ)
  w2 := ((0x8b5e9d1dc0bd110ba31f791627a29fa63ffa6093b59 * radix256 +
     0xd19621f03a6bc06d276aa4c9aef00662736f604f9988b157db5c079afae26d09) : ℤ)
  w3 := ((0xa881a78bebe28ac06484127b4f2413738d77fc46528 * radix256 +
     0xbb6d235e053a8c3c7ea18ca5d7b56708b36eb735a39d4be39e8602d6c5679d7f) : ℤ)
  w4 := ((0x3c05dba52bcf7cc1e88ada44bfa56a144af6b86c80b * radix256 +
     0xa826d0ce7c1544d080dc8562bca44c4ea4f8d22b5282c1d2495485d43437a91f) : ℤ)
  q := -((0x231dbd98d90230feadd87bc9651fea53d5e87e6c319 * radix256 +
      0x76db4d76c371f4a7853db1ed0870ff29e77051957b15398bb3ff425ac4b43ae7) : ℤ)
  nUb := 0x66e79c50bf411319d43bf94d88

private lemma cert17_ok : checkFiveDCert cert17 = true := by decide +kernel

private theorem smallK_17_le_620 {n : ℕ} (hn : 17 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 17 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (17 : ℝ) ^ 7 * Real.log 17 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert17 cert17_ok hn hp hn_ub

private def cert18 : FiveDCert where
  k := 18; b := 540; Q := 558; N := 37
  uLo := ((0x10002400 * radix256 +
    0x7bc1fa78e935a649e0f43b73324950aa6e2597492c0862352887d2d4b5a8d567) * radix256 +
    0xbf6a933fec26f9afb9cd99ff2291d7f2b9e2137882f1a84db93c98a72fbeac8d)
  uHi := ((0x10002400 * radix256 +
    0x7bc1fa78e935a649e0f43b73324950aa6e2597492c0862352887d2d4b5a8d567) * radix256 +
    0xbf6a933fec26f9afb9cd99ff2291d7f2b9e2137882f1a84db93c98a72fbeac92)
  w0 := -((0x8c932138753c7baa6eeccc8e9d89b1f37ed93beeb644 * radix256 +
      0x7cd3f0af63f4309eee8effd683c7d65935ef89f0b9510873b1fc92f92fb46335) : ℤ)
  w1 := -((0xdece404e043ccd84fe43681e8b13dcdca3a0a9970230 * radix256 +
      0x6148c939b8e874cf1eecd4e7559f655df7377796f0618a24a5a5ebdd856a56a4) : ℤ)
  w2 := -((0x146678714dc2e874520fc284ecea09d4c1eaacc5448fa * radix256 +
      0x9d2552315fafb4e007e59f26ab593e1d7c625631f6079a233b34b95bb7d81104) : ℤ)
  w3 := -((0x18aa4a558aa1b44a0cd19dc9a80b25da6b71ce2db8a04 * radix256 +
      0x9a4bc59c266702928c55612d5bdb1d7c84a43109ac3a0f2807bbfaa04b5c4a51) : ℤ)
  w4 := -((0x8c9307de6c17b21c9cbf4a2c81b44f88b422ded8fe9b * radix256 +
      0x8055b6e7a1088261f2b521edd011ffdaa70dd4a8b95ef3f9cfe53bf5c2ab1f46) : ℤ)
  q := ((0x523cac44e2f86c6d815096a671fc093575d11ab0e525 * radix256 +
     0x2ba3bd375518ffd2c12d9d2222a3424de9c587c9279d74bd1321fb59662e80d1) : ℤ)
  nUb := 0xa7ead1d828956a3c8d24c00be0

private lemma cert18_ok : checkFiveDCert cert18 = true := by decide +kernel

private theorem smallK_18_le_620 {n : ℕ} (hn : 18 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 18 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (18 : ℝ) ^ 7 * Real.log 18 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert18 cert18_ok hn hp hn_ub

private def cert19 : FiveDCert where
  k := 19; b := 540; Q := 558; N := 35
  uLo := ((0x8000980 * radix256 +
    0x11382525d8319e7c87cf7bd06cfa7a52eb22f84a101419c74dce32fe2665cb0b) * radix256 +
    0x8e6f184558af9a8ca5a0ed8754d689a059ea68dbb33b459542f2d880f8cb74f)
  uHi := ((0x8000980 * radix256 +
    0x11382525d8319e7c87cf7bd06cfa7a52eb22f84a101419c74dce32fe2665cb0b) * radix256 +
    0x8e6f184558af9a8ca5a0ed8754d689a059ea68dbb33b459542f2d880f8cb754)
  w0 := -((0x150464c359d09b37e77631440d530b60a7bf08b3fd4f * radix256 +
      0x67f02e502c212e983784e73994a8d7297c513920f5c6d05575e6fd72afeddbd) : ℤ)
  w1 := -((0x214fb8dbd47d943c3aafaf730fd9fd9d0ddfd028c307 * radix256 +
      0x51681f6dadd32b119f2403fdba7d7bbf609a461ecc8ba720416e40c4181efb5c) : ℤ)
  w2 := -((0x30cce3175732007c621ba6fad50be98902d4abaf6a69 * radix256 +
      0x7586a99d009ed4156013a17e96881c75e11113107fd822ce3771aa3f2c11f795) : ℤ)
  w3 := -((0x3b00acaa30b959b7f4287054f78de953d56a475c6dd1 * radix256 +
      0x704981bc87e2a0d4272b2ebfd215160999186de21dc0c9c491d682d4487a4573) : ℤ)
  w4 := -((0x150462de333afb70c652ee0155d8789bf49a256ea568 * radix256 +
      0x24be534427eafc1fd0ab1792cfed4039e10a51ccd11c1244194cc60e2972961) : ℤ)
  q := ((0xc4b73ae6971a84f1efba57c833b2d6bd1c613782fd2 * radix256 +
     0xe2a1eff23c694c4619960c3bf7ebf5afe7cad3c233e45e08647faea838d2feda) : ℤ)
  nUb := 0xf52ae5d47e90e030f9e276cda4

private lemma cert19_ok : checkFiveDCert cert19 = true := by decide +kernel

private theorem smallK_19_le_620 {n : ℕ} (hn : 19 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 19 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (19 : ℝ) ^ 7 * Real.log 19 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert19 cert19_ok hn hp hn_ub

private def cert20 : FiveDCert where
  k := 20; b := 545; Q := 563; N := 33
  uLo := ((0x80005000 * radix256 +
    0x4c40567c6bf1872648f758a09615d82362d5bac8cd842bf52b07e49ac4d3548c) * radix256 +
    0xa06893cfcd790058fb3c0805b0eb7c0890747a318b2272056a9f4ed1ad56ea30)
  uHi := ((0x80005000 * radix256 +
    0x4c40567c6bf1872648f758a09615d82362d5bac8cd842bf52b07e49ac4d3548c) * radix256 +
    0xa06893cfcd790058fb3c0805b0eb7c0890747a318b2272056a9f4ed1ad56ea35)
  w0 := -((0x1ffc03419bc3f9d5c2bde95ae591a23272981c77667b2 * radix256 +
      0x7f2dd2722c01f4a1695685318a404c67540fc7ea30a2619c73b38d1eca1c09d3) : ℤ)
  w1 := -((0x32b1b170138a25760738b5c51b80ee1a991051e7e2798 * radix256 +
      0xefd0d44d1a9fb4e3e39bf6a7299d0d61ac7ec72ff09c631f4d2cab6695b8dfe0) : ℤ)
  w2 := -((0x4a43fa0df603d4777d2e9be829586db73480db3b362b1 * radix256 +
      0xa7a608e5c57c8475b2e27a752d3cb240373f29ab9dd9fa4759e1330a76be98ee) : ℤ)
  w3 := -((0x59caa8664c833fc7a91ef66640b452dd2cb99306f1be5 * radix256 +
      0x9e80c1041e8ce61dce9ea8935a5161f3449c103758c86675514e02cee0d34492) : ℤ)
  w4 := -((0x1ffc01d07466233fa0d167bd4e9b1dfa0174353df1239 * radix256 +
      0xe1d2c882b2951628c76fc8eafd102ce21bbf7dd41a3026922ad1b17191ec242e) : ℤ)
  q := ((0x12b5c7a838a87d8f624d71e17e77dba5fbd836bd4c3af * radix256 +
     0x2cbc646d344729857e9d83cd607789f4ed9746d4be2ef4c90aaa3d6ff3fc86b6) : ℤ)
  nUb := 0x17ef869b5548b4a8207245e3200

private lemma cert20_ok : checkFiveDCert cert20 = true := by decide +kernel

private theorem smallK_20_le_620 {n : ℕ} (hn : 20 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 20 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (20 : ℝ) ^ 7 * Real.log 20 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert20 cert20_ok hn hp hn_ub

private def cert21 : FiveDCert where
  k := 21; b := 550; Q := 568; N := 32
  uLo := ((0x80002a001 * radix256 +
    0x5000c7e282d6b2fed5fe5ac88a79cf8f63a8f29bfe8b34bd8660f8faf7504597) * radix256 +
    0x626753c32c389c23e6bfba11b26f198f8a84ab63d25d3daf18dcc20a0a780f59)
  uHi := ((0x80002a001 * radix256 +
    0x5000c7e282d6b2fed5fe5ac88a79cf8f63a8f29bfe8b34bd8660f8faf7504597) * radix256 +
    0x626753c32c389c23e6bfba11b26f198f8a84ab63d25d3daf18dcc20a0a780f5e)
  w0 := -((0x5d27654a18a60fddd6af9ed7eb0872532942a31edaea29 * radix256 +
      0x2278f4d488dee5aa0e013c4907c648a6ab76a673beba66b5db6e9314dc30d43) : ℤ)
  w1 := -((0x93a53a554a43f83e63d4f92a171431625d1914c8d15378 * radix256 +
      0xceca384ff671907d5a2adb669f7393a8b17225831665d03f55f4af0dddb9fe85) : ℤ)
  w2 := -((0xd84bf01f45eb3cb2921642072a803510fde23ab280183e * radix256 +
      0x214680f0cedc44d67be3a0a18fe8bc4b217a0a976273103c6f1f9aee1d6e3ea) : ℤ)
  w3 := -((0x105841a84d92c519dec17d9024216e45fa96685d84465cd * radix256 +
      0x1276f50fd98ec1f15b1e213261c37f8272c6f761287600f927bb4cdb8fc42cd7) : ℤ)
  w4 := -((0x5d27633085dd8b3f76eac12e3b0da7e0a2848badf3e049 * radix256 +
      0x80614b0d994224a9a63152773f7feb5be8a61e00668e27702acfdd18a901137) : ℤ)
  q := ((0x367dfc3ded1c4c7b1f2e8ebf462f955274a9a711c46525 * radix256 +
     0x5304c8c40dda772520ab6c4e88221a02da4aa1bb1c64083318eb9e413da23091) : ℤ)
  nUb := 0x24a6648facb91605015d375f6a6

private lemma cert21_ok : checkFiveDCert cert21 = true := by decide +kernel

private theorem smallK_21_le_620 {n : ℕ} (hn : 21 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 21 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (21 : ℝ) ^ 7 * Real.log 21 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert21 cert21_ok hn hp hn_ub

private def cert22 : FiveDCert where
  k := 22; b := 550; Q := 568; N := 30
  uLo := ((0x40000b000 * radix256 +
    0x2e100e5744e992c9ae67b17b77fa74f8228b464f83c11de1d185d31aab36e6d7) * radix256 +
    0x4fbb5b6f76b1edc1741f27364f89ff9bbb80389025285370094fd413c9da2849)
  uHi := ((0x40000b000 * radix256 +
    0x2e100e5744e992c9ae67b17b77fa74f8228b464f83c11de1d185d31aab36e6d7) * radix256 +
    0x4fbb5b6f76b1edc1741f27364f89ff9bbb80389025285370094fd413c9da284e)
  w0 := ((0x33dad797e95694fb41be0f87feca779ee11c081bd277b7 * radix256 +
     0x22fa319eccba3dce2a20533ef32421fab0c66bc441e4d9deba1ebd5d23fc74c3) : ℤ)
  w1 := ((0x52302084feb76ef1e2a8a863d635ac5741ca7cbd031fec * radix256 +
     0x606e23d4c9af9e1a39c488d4eabb9ebc5f2c46f55b2e7488081c06dc57797f22) : ℤ)
  w2 := ((0x78673a9dd00277e6c19b9bcbd5884782f107a02ff07941 * radix256 +
     0xc1b5a495dd319de1fac991eeb0f4d409b19935a6f30dac5d6fc2de5ebf1f88e3) : ℤ)
  w3 := ((0x919331880e16d12815292783b07f42229f9e6893d28470 * radix256 +
     0x6b9f4faedea052000cd04a698c16c3252416cfe954a25755096511867e50088) : ℤ)
  w4 := ((0x33dad7024a233750fdbd081adfbc939b3f910477d5d8bb * radix256 +
     0x72a5f2e796b94dc1114b006beb4c259193ef9d57ece29dcd0c7c20434c227632) : ℤ)
  q := -((0x1e55546ba6ceb0a461d2b84d6503c3139997e608a46c08 * radix256 +
      0x8b5e741099300ea6f60225b7def3c27a4d77253b67652234ce9f94e52aa48e00) : ℤ)
  nUb := 0x32c1d5816d7f8d93b570436cd00

private lemma cert22_ok : checkFiveDCert cert22 = true := by decide +kernel

private theorem smallK_22_le_620 {n : ℕ} (hn : 22 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 22 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (22 : ℝ) ^ 7 * Real.log 22 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert22 cert22_ok hn hp hn_ub

private def cert23 : FiveDCert where
  k := 23; b := 555; Q := 573; N := 29
  uLo := ((0x400005c000 * radix256 +
    0xc94020b9c5daccdce0a9363d85cda770b0504eb834a8b8b9c07f3a318724aae7) * radix256 +
    0xcc97eac20dd39958ff13251f5a1026a63b3279bfb753785216c3d3def7e874f7)
  uHi := ((0x400005c000 * radix256 +
    0xc94020b9c5daccdce0a9363d85cda770b0504eb834a8b8b9c07f3a318724aae7) * radix256 +
    0xcc97eac20dd39958ff13251f5a1026a63b3279bfb753785216c3d3def7e874fc)
  w0 := ((0x942f2e16de03df82519203f77c8a0c3d4d1c638ac0d56a * radix256 +
     0x8ae864d8b853f72fa9c198150b47b3cf19ff4935e214eb7d07ab9cd4e6c1dcd) : ℤ)
  w1 := ((0xeaddd67b1958a946da642606705b0a3b0bd7526e5d4a1e * radix256 +
     0xfa3470446f56779fd4c54c5592296493fdefc01b88e12d2a9caf3a484beaaa62) : ℤ)
  w2 := ((0x15812c2a3c10af69dceaa1d61f13ed1a82fdcebe010e27b * radix256 +
     0x806f9203d9798e0a6a80f401cafda4421f253f0d1050b47e7b7687b958670ae2) : ℤ)
  w3 := ((0x1a00183af5a034f520c950ce7c46e92436e49d87cceade6 * radix256 +
     0x1b66f6c9d407cd8141f5bcae9080d1e393cc12f4d9c74137b774cee7c9685a02) : ℤ)
  w4 := ((0x942f2d41150ad7d81172e40529d9cceed1e0e9e07dfe37 * radix256 +
     0xd689bff7623035a0617f09872de2abbc96c03b92b9b09ee990441f0b765ab22f) : ℤ)
  q := -((0x56aeb9a675aa3507baa012d1caf34f911f18ca0d9002b1 * radix256 +
      0xa03556f2057a51d4a426c735d2886077d5d72f0e0e498e5e7e98f35978fbd80b) : ℤ)
  nUb := 0x4b3838addd7e23a015d4fd195ea

private lemma cert23_ok : checkFiveDCert cert23 = true := by decide +kernel

private theorem smallK_23_le_620 {n : ℕ} (hn : 23 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 23 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (23 : ℝ) ^ 7 * Real.log 23 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert23 cert23_ok hn hp hn_ub

private def cert24 : FiveDCert where
  k := 24; b := 555; Q := 573; N := 28
  uLo := ((0x2000018000 * radix256 +
    0x1b600252203769617d9069392036cc40a7b4e4b8208b9ca90ae7ac9467fc74a8) * radix256 +
    0xa6890702cf1e60a92fb355cf6044e38dd03d03e7795c2e0b84bae06601b3c769)
  uHi := ((0x2000018000 * radix256 +
    0x1b600252203769617d9069392036cc40a7b4e4b8208b9ca90ae7ac9467fc74a8) * radix256 +
    0xa6890702cf1e60a92fb355cf6044e38dd03d03e7795c2e0b84bae06601b3c76e)
  w0 := ((0x3adbe57c1483c82748873715b15e3bffff188808215a50f * radix256 +
     0x62a8703fffc3e161e54f4a49a1f44cae505769691edc3cf74ebb17a16443e344) : ℤ)
  w1 := ((0x5d4a0d0113af7e335e1a2afbc24e02ea24e7716e516ba4f * radix256 +
     0x23d29be66b7fbf6e847dc6b0e3db74b38137c80f62f6324e709e87b8b8807ff7) : ℤ)
  w2 := ((0x88aa9271269d5f7ddcdbc0d0d0066268835f5451a011ebd * radix256 +
     0x688238102743708fcc8abd65501f7cb46499a02c9a9cd4608845824edf27de1f) : ℤ)
  w3 := ((0xa53ceee5b4fb4f9cb2baefc6416102925506323ebd80411 * radix256 +
     0xec19c91547e8f1142ba49a92441fc7c2b6f65d9b60bb0bbfd46f6fb888063b3) : ℤ)
  w4 := ((0x3adbe5519f512e48240084315b43713898b25617a8d0aad * radix256 +
     0x85cf91fc66ce4d47672973bef5be3c9de74f2b3daeeb792e24a4187073016d80) : ℤ)
  q := -((0x226e2b1cea8cd7ff842cb243afde2a931e3ec44afcbf8d8 * radix256 +
      0xe77446f93b3a3443ddbc82cc7698ecabf207bae9a5621e708e8260a6b43bb9d) : ℤ)
  nUb := 0x655319b5720df453b0046b90000

private lemma cert24_ok : checkFiveDCert cert24 = true := by decide +kernel

private theorem smallK_24_le_620 {n : ℕ} (hn : 24 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 24 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (24 : ℝ) ^ 7 * Real.log 24 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert24 cert24_ok hn hp hn_ub

private def cert25 : FiveDCert where
  k := 25; b := 560; Q := 578; N := 27
  uLo := ((0x200000c8000 * radix256 +
    0x76c0053d68411cc35b923d384ea10bedd87fbeb5bd4a54455b2e6d28ac118751) * radix256 +
    0x207d8f6ccfc09bfe48163cf186c5c1cc24ae43f047e9ec834160dd0d21bd13ea)
  uHi := ((0x200000c8000 * radix256 +
    0x76c0053d68411cc35b923d384ea10bedd87fbeb5bd4a54455b2e6d28ac118751) * radix256 +
    0x207d8f6ccfc09bfe48163cf186c5c1cc24ae43f047e9ec834160dd0d21bd13ef)
  w0 := ((0x19b3ffed9ba799fed5116d847c1dbef23d0a81e2e6a0a34f * radix256 +
     0x4fcc60ca61e2b2ce3b711a0a83c762a31e50cf01086258fcb8f4b9b58d3a43c5) : ℤ)
  w1 := ((0x28bd0d84f3d0080e2f3adaf6c12299effd0d103e6a42f241 * radix256 +
     0x388cac66c546eca5d5673ac4d863d29c3202e5da59e52ded6b0b1ba20a312f9a) : ℤ)
  w2 := ((0x3bae49453cdf2d3bd17ccffe04168381a37348eb04261185 * radix256 +
     0xac1fca7b6256ecf1ac6ba447802887632b031b2f7b31176e3ff3d0273f7338d4) : ℤ)
  w3 := ((0x48286504757057f014e5bf8f489a449d12fe74476f4a4e4a * radix256 +
     0xc6e9ad29be498f2ef5fc157e2c8c23ea1798ba79c618abf4104adbeee1b94560) : ℤ)
  w4 := ((0x19b3ffe4566ba93619e0762bc3e8cd45cbfa71b7f594d5a7 * radix256 +
     0x1bc2f897b757eb372936b37fa8081ed657f34853885b5215421ec9cf133ddd35) : ℤ)
  q := -((0xf090e69797a038ed58aa6db81110805f026b06a6d622407 * radix256 +
      0xaf3551247f84d58941b34e09442e45244229e172998aa64a9e4ab94f23eb47cb) : ℤ)
  nUb := 0x9211ff68f195c4a58ef02a07fc6

private lemma cert25_ok : checkFiveDCert cert25 = true := by decide +kernel

private theorem smallK_25_le_620 {n : ℕ} (hn : 25 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 25 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (25 : ℝ) ^ 7 * Real.log 25 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert25 cert25_ok hn hp hn_ub

private def cert26 : FiveDCert where
  k := 26; b := 560; Q := 578; N := 25
  uLo := ((0x10000034000 * radix256 +
    0x100c005e33026046204cb0d496b30f67a54e200f4c3058cc0971666f06e58a46) * radix256 +
    0x7011d17d936dea48a6d4657f45021ef4e40c5ac06203b20f2a8bcc001ff3cbc)
  uHi := ((0x10000034000 * radix256 +
    0x100c005e33026046204cb0d496b30f67a54e200f4c3058cc0971666f06e58a46) * radix256 +
    0x7011d17d936dea48a6d4657f45021ef4e40c5ac06203b20f2a8bcc001ff3cc1)
  w0 := ((0x1c8676363d27b5767d4a0fbf385aa3586a6a561010df814d * radix256 +
     0xa1bc40e2f2fc42db97065d913fc0700f4c9b0100f672915ec84b82c9f51f3f77) : ℤ)
  w1 := ((0x2d3620c8956f4190e455ec4915c0b765523575a5b9982a11 * radix256 +
     0xe8a3277f9fe69dc87ff218b1d207439d125f597c66ffdbe19beac9b72e5b0b55) : ℤ)
  w2 := ((0x423bca87c6922ebba58ba0ca1de1f825cd985bee9f4f2672 * radix256 +
     0xe3da799a002c8b67b1e76d90172a4c0f4280a9d4e784a2cce52ee73feb843267) : ℤ)
  w3 := ((0x50149a1b5332f73851d807afbdcd021fe6b39f0af907f94d * radix256 +
     0xca39ca063fc5fd1b88247466b359ad80cb695f9eaac3afe3907ad432831d785e) : ℤ)
  w4 := ((0x1c86763118406e26fe2ce2a1458c646cad1c58658d21ffe2 * radix256 +
     0xe7dde4834e4575f974c00de9812862b21fa5a57dde1d3a0dd6fec661dfc35491) : ℤ)
  q := -((0x10afab0c16ff5a08736405d75f15c4e72a4b4e20b775c1e8 * radix256 +
      0x8d855ae84f6bed5076de36df3d84cf251bfc4137f88033b14bc9c95e9437bd34) : ℤ)
  nUb := 0xc037f32dee69a6c8f98017cac20

private lemma cert26_ok : checkFiveDCert cert26 = true := by decide +kernel

private theorem smallK_26_le_620 {n : ℕ} (hn : 26 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 26 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (26 : ℝ) ^ 7 * Real.log 26 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert26 cert26_ok hn hp hn_ub

private def cert27 : FiveDCert where
  k := 27; b := 565; Q := 583; N := 25
  uLo := ((0x1000001b0000 * radix256 +
    0x453000d2c302c234a9d1c60d71efc07a0a9a83a5e9677cab42f1654a610f5bca) * radix256 +
    0x7aac36a1529d5a464ab81074d2034ffe73d93b5bd135b7955aaecaa545cac776)
  uHi := ((0x1000001b0000 * radix256 +
    0x453000d2c302c234a9d1c60d71efc07a0a9a83a5e9677cab42f1654a610f5bca) * radix256 +
    0x7aac36a1529d5a464ab81074d2034ffe73d93b5bd135b7955aaecaa545cac77b)
  w0 := ((0x5dd89750c4a6e5c6d2c0cb1c3d232691ee708c8d53a858cc0 * radix256 +
     0x31159de7f7a4e3add9826808e006885c3f96de0b8c786848ac99b59b3fed4546) : ℤ)
  w1 := ((0x94be137184996cc7075973c29200f371a9d81687d6fab5ae1 * radix256 +
     0x58afdca8470a2c32f7ddd1bc3fcea894867d36040efb84d59089976223a01281) : ℤ)
  w2 := ((0xd9e75f7c236610328156c90d4df4c0b7144f45f8d180b437d * radix256 +
     0x35db73c2fc856f6849100e90a5745300735fb31c88f417db0bcc0364aaf9f5a9) : ℤ)
  w3 := ((0x107758dd379e3a6ce6952a7d28baa9bb2bc33fca1c5bbdc42a * radix256 +
     0xfee5bb97aa97335e57c17442eaa69ad939b8ac5272e40fbbbf08efd2ca0a4810) : ℤ)
  w4 := ((0x5dd897484e644e67e69fd6250d772d101f8cf62900c63049d * radix256 +
     0x46f6af7712765f5b26695c3ad74f8e9d107266d7413ad32a65b20d15bf6fc964) : ℤ)
  q := -((0x36e57cf17a5de414b7785afd2b9dbe8c3b2599d547334b3a8 * radix256 +
      0xa157f7b5025eac117bf202e77922eb5a0ce13a8f63f6c42576381168770f8b55) : ℤ)
  nUb := 0x10ea0884ca85dd1e98ddbda916a0

private lemma cert27_ok : checkFiveDCert cert27 = true := by decide +kernel

private theorem smallK_27_le_620 {n : ℕ} (hn : 27 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 27 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (27 : ℝ) ^ 7 * Real.log 27 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert27 cert27_ok hn hp hn_ub

private def cert28 : FiveDCert where
  k := 28; b := 565; Q := 583; N := 24
  uLo := ((0x80000070000 * radix256 +
    0x94c000ead40197c18af02322a697b30cd0d1966db64004a6ec084b608b484d6) * radix256 +
    0xa0b435b76705089a190c1e7b4511f99beaaedea97b73dffa3cb2aba7521e9458)
  uHi := ((0x80000070000 * radix256 +
    0x94c000ead40197c18af02322a697b30cd0d1966db64004a6ec084b608b484d6) * radix256 +
    0xa0b435b76705089a190c1e7b4511f99beaaedea97b73dffa3cb2aba7521e945d)
  w0 := ((0x34439097752990700a71e9cfd6e2b414e600e9ce51e64e3a8 * radix256 +
     0xc3159ce6cc71a4faa254416d257a9e9667c7d6c6e0eed50217560ee96c81d204) : ℤ)
  w1 := ((0x52d61bc6c1173f3c79d9718303b49b5cee505789eb10bad5f * radix256 +
     0xd0f5ba73a4a59afc146867a45e338a5b24669e366c7ff28a187f1ae7f58558d5) : ℤ)
  w2 := ((0x795a632ec12a60595c23db9d95de6cdcf55fafc721429b4ee * radix256 +
     0x695c02d8cc13f0b92c08984ece4082f752014a49a2e4848e5f6158affc84f313) : ℤ)
  w3 := ((0x92b92fe79375e69d513d7e7dbb7ac5e1fb3542e8d69d8d60c * radix256 +
     0x9e733ab1eb95ef7198b6cb90b9c01dbdf15e499387e1ab31997d226b6615c5fa) : ℤ)
  w4 := ((0x3443909519f480688370263767427581ba8c2ea5a410876c2 * radix256 +
     0x675ead1f5651481c839622bfe732c75af252159e4d095a3181cf9616c85e071d) : ℤ)
  q := -((0x1e928b6bc63fbd5bcaa04e3a096208b2c5264251a2ea0abbf * radix256 +
      0x19661083c5df9ac34137a429347b2059d5a71dd2c20b4c18ffb92a5bc4092f1f) : ℤ)
  nUb := 0x15d15bf11ae59653d5a624d26e00

private lemma cert28_ok : checkFiveDCert cert28 = true := by decide +kernel

private theorem smallK_28_le_620 {n : ℕ} (hn : 28 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 28 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (28 : ℝ) ^ 7 * Real.log 28 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert28 cert28_ok hn hp hn_ub

private def cert29 : FiveDCert where
  k := 29; b := 565; Q := 583; N := 23
  uLo := ((0x4000001d000 * radix256 +
    0x13f000104a900ea42a4dfa5569e9f8f0a7fc7c977c66a833159c209667be6b9) * radix256 +
    0xa1cdb9b1ebc6d933b165cd8ee1916aadd1f5c9211ae273a8949e0e8f695a5c45)
  uHi := ((0x4000001d000 * radix256 +
    0x13f000104a900ea42a4dfa5569e9f8f0a7fc7c977c66a833159c209667be6b9) * radix256 +
    0xa1cdb9b1ebc6d933b165cd8ee1916aadd1f5c9211ae273a8949e0e8f695a5c4a)
  w0 := -((0x50e3dfeed42348f06f625d4cb8fd807fa4b4b4a2a0129247 * radix256 +
      0x2f160a56726d762a73e878169eb8218c6c71212721efb99d19ea6432841ddf11) : ℤ)
  w1 := -((0x803534763fc9407adca2b0e34cb8304ef3bff13202e16a82 * radix256 +
      0xf332ab123c53c064f07604fe7387969f7393eec26ca640d7d0c2e3c4242b686b) : ℤ)
  w2 := -((0xbbd232363367004e7e357d8d3f6ff63c67fef1bf7f0d1105 * radix256 +
      0xc06e05fac110acf58d7637a00c90bf48caf32be3993969dc99ee2fb82d88d98) : ℤ)
  w3 := -((0xe3165aa466481bc940b2a500345a4a4b1bc24f4dfa6430db * radix256 +
      0xa2611f17847ff5f0f61b1d2e6db0a17fa2a6bc1cf44c8a2b497471cde7d5c2a9) : ℤ)
  w4 := -((0x50e3dfed0156b059aadf0e1e87b54b496bf22cf4368ca0a4 * radix256 +
      0x59ab1c617e5bbb65bb50e7e4672130b943653e0d6c4657b1cdf18257050bff4a) : ℤ)
  q := ((0x2f5154b80ba0939ac21e121e37b084b2ebe77a291868daf0 * radix256 +
     0x5f50295c2b016bd2e8e7707397bc3ec6f651774a74de7c45256db4a6c642c656) : ℤ)
  nUb := 0x1be48974c21368c00181a06a9c31

private lemma cert29_ok : checkFiveDCert cert29 = true := by decide +kernel

private theorem smallK_29_le_620 {n : ℕ} (hn : 29 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 29 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (29 : ℝ) ^ 7 * Real.log 29 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert29 cert29_ok hn hp hn_ub

private def cert30 : FiveDCert where
  k := 30; b := 570; Q := 588; N := 22
  uLo := ((0x4000000f0000 * radix256 +
    0x555000240a4010beb08843acd240ba2286af2e765d455cdf63f2704c9a54edc) * radix256 +
    0xde51318147c65f7d79f59ac2a5b61b589444dff82c415d2516578914785f3827)
  uHi := ((0x4000000f0000 * radix256 +
    0x555000240a4010beb08843acd240ba2286af2e765d455cdf63f2704c9a54edc) * radix256 +
    0xde51318147c65f7d79f59ac2a5b61b589444dff82c415d2516578914785f382c)
  w0 := ((0x47d37cce444a33339a8046837c4e7ad05b74635dd0741e4466 * radix256 +
     0x76837b51a592d274216592ca386087e89b7e33d445ed6d69b1ae19947ce9c87d) : ℤ)
  w1 := ((0x71d77a6bac28e3b9a94ddd723b1e368563caeeea3b5c6982d1 * radix256 +
     0xa294ac4fe178607f5f4a8f0a99b311c96b4e75a951f750f7f6f6f4500ce4c846) : ℤ)
  w2 := ((0xa6c66c82ea493fb070be4cb7c5f4bd14c59c279e796b972501 * radix256 +
     0x3d412c1c6f4e61ac3200cf1c35e7c4f1443c3839d268b94711ceda21e931bfd0) : ℤ)
  w3 := ((0xc9a4341f25049e9e54a2bd30edce847ac3f1226f795b17dee2 * radix256 +
     0x7d8a37d2995956e2732de4711c09747734574af7d7ecf26270f63ccfb7342333) : ℤ)
  w4 := ((0x47d37ccd750b20084e58fa56a37dc01bba59131e3615c39a21 * radix256 +
     0xd989c8a0c4aa73ae2ea0ef18565c63eaa90395f3f44a94000252cd3a22b041c4) : ℤ)
  q := -((0x2a03fdb3cdafc5cd8797716466ba92ad2f357517d486e9905d * radix256 +
      0x267fd652f7647860dc54441235d37605684e261a32d9a9a49487b47bd3f9e586) : ℤ)
  nUb := 0x26276b47176e7bc5d72c13f92800

private lemma cert30_ok : checkFiveDCert cert30 = true := by decide +kernel

private theorem smallK_30_le_620 {n : ℕ} (hn : 30 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 30 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (30 : ℝ) ^ 7 * Real.log 30 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert30 cert30_ok hn hp hn_ub

private def cert31 : FiveDCert where
  k := 31; b := 570; Q := 588; N := 21
  uLo := ((0x20000003e000 * radix256 +
    0xb6200027bbe00988a1226e0cd6854e431a6b7da860660b54599da93003b585) * radix256 +
    0x8849e8344a65a1903a6b409fd928e696374e94a4bea28800a4ba2c5ffbdce2a3)
  uHi := ((0x20000003e000 * radix256 +
    0xb6200027bbe00988a1226e0cd6854e431a6b7da860660b54599da93003b585) * radix256 +
    0x8849e8344a65a1903a6b409fd928e696374e94a4bea28800a4ba2c5ffbdce2a8)
  w0 := -((0xaf0d542721df4c8a5597cdf0dc5914a0aa547588292a6d054 * radix256 +
      0xcfa0357ce02895b8c1e97be6c0e9f3e21b08b40b342210d09601eebb72cdd761) : ℤ)
  w1 := -((0x11573721006a8251b5eab8088415643bbaec66f92ad23e85f6 * radix256 +
      0x178bd5eba26bad86e6918daf0aa4eab52d4d2b3e88441306d242343f553ac3ce) : ℤ)
  w2 := -((0x1967553b54ee7e7078f7d705b7eedc7b34e398a82f960fa42d * radix256 +
      0x4ed14c4e791443e1fc50da9c339daf66840a1e8397e88877e067681f58060f1) : ℤ)
  w3 := -((0x1eb6eeb4114b5e4badf371ac839e79d8a3423b4789bf25c6e8 * radix256 +
      0x747bfb7da4fe129d06675f99706abec1267a1ba26d663dea05b77df32cc97a2a) : ℤ)
  w4 := -((0xaf0d5426255354d688b3868e793f8cb474dcd0ec03c6a0006 * radix256 +
      0x5e9efe4bbc11e6666b7882478c40aa6eb685b82e2c188aeeb4cfa1d006752e08) : ℤ)
  q := ((0x66661e052c7541f0bfd399dceb79ad2678500c35dea21880f * radix256 +
     0x24fdc5e19e4193121936790a5b96db992804480290485875c0e8fc8258ffd032) : ℤ)
  nUb := 0x2fff7b642c0a3a3681eaaf8e4f50

private lemma cert31_ok : checkFiveDCert cert31 = true := by decide +kernel

private theorem smallK_31_le_620 {n : ℕ} (hn : 31 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 31 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (31 : ℝ) ^ 7 * Real.log 31 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert31 cert31_ok hn hp hn_ub

private def cert32 : FiveDCert where
  k := 32; b := 575; Q := 593; N := 21
  uLo := ((0x2000000200000 * radix256 +
    0x30800005758000acfd1016bee3a31e477088d752b40c1d828c2f2486ebe2b54) * radix256 +
    0xef43fd34221085f222dc4b9df0bafec46e4074da9df048968c0fb53a0f35a1a3)
  uHi := ((0x2000000200000 * radix256 +
    0x30800005758000acfd1016bee3a31e477088d752b40c1d828c2f2486ebe2b54) * radix256 +
    0xef43fd34221085f222dc4b9df0bafec46e4074da9df048968c0fb53a0f35a1a8)
  w0 := ((0x1906776889bf59fd6642bd8902aebd1d602a18137d95d54d362 * radix256 +
     0xd2802729b0ddc0c503484838fd8b3f830b381079ff77d98a8721433c48001f22) : ℤ)
  w1 := ((0x27aa025243828ce2cfa63b247e60587d5005f24d2a99d03a265 * radix256 +
     0xaf61d3c0aa2e4a7ada78a0487838854f3d0581b7c69b7f16516cd2bf841957db) : ℤ)
  w2 := ((0x3a1b5abad5c160e15443e596f3def11ca475fcd8c39d57f09df * radix256 +
     0xaf8df5329055fd2834423d151eb0fc26ab95338a357006f61702d66cb4a7e62a) : ℤ)
  w3 := ((0x4641399f826b469fbaaae0eb4e75fe1aecb5598d565dc7f2f6c * radix256 +
     0x23417fcd0681873acde211181d38dde7f058aea983c03490efc9ef0ae407e0ee) : ℤ)
  w4 := ((0x1906776877b2101549eee94023c8f878d062e07f917c431c655 * radix256 +
     0x7ee287305f63f05c8457b1579d000f24e0ba67d1cb620aba4700d8bebbf43520) : ℤ)
  q := -((0xea38aebd14d6e33447131c5ec45d40f2629ce0f6d7ca8cf884 * radix256 +
      0x760aad78417e5a33cc5ce03ebfb24e62a8b4c061ff70c181712fe649b352407b) : ℤ)
  nUb := 0x408d6b4969321ac60d33c0000000

private lemma cert32_ok : checkFiveDCert cert32 = true := by decide +kernel

private theorem smallK_32_le_620 {n : ℕ} (hn : 32 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 32 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (32 : ℝ) ^ 7 * Real.log 32 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert32 cert32_ok hn hp hn_ub

private def cert33 : FiveDCert where
  k := 33; b := 575; Q := 593; N := 20
  uLo := ((0x1000000084000 * radix256 +
    0x67200005fb940061b6c6069f3586f7c775cdf9f2cd0ecf43cd081211353cab) * radix256 +
    0x253f400294d67808c69fbc0468d5cb8a05603a086ddc3500916beccb5fcc77ea)
  uHi := ((0x1000000084000 * radix256 +
    0x67200005fb940061b6c6069f3586f7c775cdf9f2cd0ecf43cd081211353cab) * radix256 +
    0x253f400294d67808c69fbc0468d5cb8a05603a086ddc3500916beccb5fcc77ef)
  w0 := -((0x40377c2cac1c3c7199c2cabaa4d5964c0fecf7683c8f8af3996 * radix256 +
      0x9aadcf9be3980c1562e460581230a9189b6b0ab1e04ebb7df1d5150e5fc75e43) : ℤ)
  w1 := -((0x65c7f7a3fbed276125102d9eb5e0f6fbdfb2ee467d4d3ac4aa8 * radix256 +
      0x1a764556df61616e5fb5acc260b557093a571f19da1fd0e83ce98a01b4d86d5f) : ℤ)
  w2 := -((0x951b4d5e312613650adbdfa200293fd98b9e7ba454066b1df8f * radix256 +
      0x9ce965f196359e3a456a962f34d25e00c93edf6c6d489a3c218b11b8c8ea4582) : ℤ)
  w3 := -((0xb447782361710e902061cb018b91f9ac6f22a9dceede734505a * radix256 +
      0xddcdaa757ef2b6f34e23ac8e6ce3e7aebf9762b94265fb7da4ee6af823e18d85) : ℤ)
  w4 := -((0x40377c2c94f2f1f8fa4c1f83a99bdbba577d3ece967e792f02c * radix256 +
      0xec12a83f583a26e031b49762d151adfc7ac05bc1267bc54159db8e9cc1fe4bd7) : ℤ)
  q := ((0x25907b7a1618816f4ecfe31b8b9dfd2da31417f35dac733f5cd * radix256 +
     0xf96f61f22ffa6265d18a0e8da1615933d72f89206226e99ed4bf4827c69788dc) : ℤ)
  nUb := 0x501177c24ed09dc0194f8b4486b0

private lemma cert33_ok : checkFiveDCert cert33 = true := by decide +kernel

private theorem smallK_33_le_620 {n : ℕ} (hn : 33 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 33 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (33 : ℝ) ^ 7 * Real.log 33 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert33 cert33_ok hn hp hn_ub

private def cert34 : FiveDCert where
  k := 34; b := 575; Q := 593; N := 19
  uLo := ((0x800000022000 * radix256 +
    0xdae0000689f80036fee381eb4e7791e03171e3ace751e148fa5bd56caac10) * radix256 +
    0xfb28874061d57be427c7a66d6e7c56307c699dc9e2cc1d5b4b21ac8c1e9d44e6)
  uHi := ((0x800000022000 * radix256 +
    0xdae0000689f80036fee381eb4e7791e03171e3ace751e148fa5bd56caac10) * radix256 +
    0xfb28874061d57be427c7a66d6e7c56307c699dc9e2cc1d5b4b21ac8c1e9d44eb)
  w0 := -((0x36035802b56d32e3f84e7e402030ae31c29ff3a499451b6272 * radix256 +
      0x481591ef7f71efbc7d81214e56fab95df1e1e8e0307717954a4e6294ebcbdbfb) : ℤ)
  w1 := -((0x559bd246dddf3d23fab123128c365b7c2cce26b4d74ccc4f00 * radix256 +
      0x328d970b2c05b63f23ea0fede215848a00b8f4ceb866c7f7af96010949127ad9) : ℤ)
  w2 := -((0x7d6a1918481b406a9d3873abf607e4d1a4c7e1ecbc9c3c40cc * radix256 +
      0x503ab9f0c79695ad771f4fb2426f22b8c403f21acd8271958a8b2a35582e7580) : ℤ)
  w3 := -((0x97a242fb9906149e016fc2fffd1f8fee685abcd8d27aebdd03 * radix256 +
      0x9dbc51a10ba6e6565b30046ae7317559e4766f31507cf315a9781865ea53a8b1) : ℤ)
  w4 := -((0x36035802abaf9e66557031de1755622ff4d391235c7f371928 * radix256 +
      0xe5f2637ec0b5fe84e88d56666ba9b00c7445d895e1ab70a0d91142dd2dff3e44) : ℤ)
  q := ((0x1f987a455ce56877fad9250262af6961926e412aa52b3eae1f * radix256 +
     0xf02706a7b4da2a2a4ac050f4525118a2cecc6ff440f491e26cad733a2c41e30d) : ℤ)
  nUb := 0x62ad43386c0eb2abe1615a18697c

private lemma cert34_ok : checkFiveDCert cert34 = true := by decide +kernel

private theorem smallK_34_le_620 {n : ℕ} (hn : 34 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 34 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (34 : ℝ) ^ 7 * Real.log 34 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert34 cert34_ok hn hp hn_ub

private def cert35 : FiveDCert where
  k := 35; b := 580; Q := 598; N := 19
  uLo := ((0x8000000118000 * radix256 +
    0x39f80000e41d8003db206011b934ead4ef76d1b3ae3293005158a6339d4299) * radix256 +
    0x7efd79ea1af4a3b1e58b4f74c3364d1a006f27652f14f3b53dbf61e4d27257c)
  uHi := ((0x8000000118000 * radix256 +
    0x39f80000e41d8003db206011b934ead4ef76d1b3ae3293005158a6339d4299) * radix256 +
    0x7efd79ea1af4a3b1e58b4f74c3364d1a006f27652f14f3b53dbf61e4d272581)
  w0 := ((0x7c80b463c837fdc9fa308f2e8cf7b65fb3fc2bb4bd4017032e94 * radix256 +
     0xf6273cbe8f89b4be23a56ec3bbfd74a4a7bc66b33dcf88e64dcd16d8b9d8131d) : ℤ)
  w1 := ((0xc5550aaa6c0b917646273c8fc65ab8fdefe41bdf9cb3c4dcba7e * radix256 +
     0x69e714bf116920261c51b1399f37973cf3d5cb19daaf78cb0edfc740c6a15c2) : ℤ)
  w2 := ((0x1211620dd972b94754791a6c02c248eae09d79b6345598c3580b0 * radix256 +
     0xa0cb7fd22ba748a098ed800302de3d338df23a0bd22bd7a65f63551d87bb5441) : ℤ)
  w3 := ((0x15d85fe889562067faffec903c573902ba00e5ed138e2175326d6 * radix256 +
     0xe28eaadb0529e832f649eca805856d638f757342fdf49e0e075de7385604b8d4) : ℤ)
  w4 := ((0x7c80b463bcfe144d3823719bac255e34b48c3364e0a6ee3e4490 * radix256 +
     0x82a2a2939257281716a762da06ad517c0f1f3df513680c7f3fcdbfac2fe5532b) : ℤ)
  q := -((0x48d45648128cb4441d7a896e37b51171a382b05c828aae87c531 * radix256 +
      0x190d619a538886e2f45ec4055e6f79c46a1bb65af9a8b47a1be32663abc7cb60) : ℤ)
  nUb := 0x81f00f2a0f097f49ee8c3e5d41db

private lemma cert35_ok : checkFiveDCert cert35 = true := by decide +kernel

private theorem smallK_35_le_620 {n : ℕ} (hn : 35 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 35 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (35 : ℝ) ^ 7 * Real.log 35 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert35 cert35_ok hn hp hn_ub

private def cert36 : FiveDCert where
  k := 36; b := 580; Q := 598; N := 18
  uLo := ((0x4000000048000 * radix256 +
    0x7aa00000f816000227ea4c05182ba38c8d0d0c9fe1da250bc7c4e9b9d0023) * radix256 +
    0x11e15322ade6874a9baaade7870b38c4c32ddab1a5832c7a338b2ed334753456)
  uHi := ((0x4000000048000 * radix256 +
    0x7aa00000f816000227ea4c05182ba38c8d0d0c9fe1da250bc7c4e9b9d0023) * radix256 +
    0x11e15322ade6874a9baaade7870b38c4c32ddab1a5832c7a338b2ed33475345b)
  w0 := -((0x2a76f281417cb4da74e2b29a98e00c10a1284ee588c15a409382 * radix256 +
      0x6343dc767f8a7d3d4b8624aef78910d732000cd745d85712db51f43359534cc3) : ℤ)
  w1 := -((0x434e0b36106ebcc62575bc249eba5b2895830ffe0158b8b7db07 * radix256 +
      0x75e005772027a9b3360a7af661f1ab48ec814600f2b03aa2cd180f2ea827518f) : ℤ)
  w2 := -((0x62998ed3c0a3c7bc75041c2f1caa7ce58d46995eaa5788490167 * radix256 +
      0x13f3335fac7655b6e79b6e56fdc384b33ec2613975b3af8599fde7a19aee6430) : ℤ)
  w3 := -((0x77369b7c6da816e4720e059b195597e305a5f7db8fcdf484c2b4 * radix256 +
      0x594282031fef31a6ec44f1d956f457fd1de1b1a8e7392ada60c0ee1ded92134a) : ℤ)
  w4 := -((0x2a76f2813f929928cf41c38e22ea22803be91d42331c3c167e79 * radix256 +
      0x2d89b2dcf9c377d3183d401c968954c22a43f1272ada544f793c44a701fc905f) : ℤ)
  q := ((0x18d718b50f6656f34b2d770e8be5a719ef359d93fdfac6153dd5 * radix256 +
     0xa89fe515303bda435b14cb238ffe7779fd0ce213226c003b1c23ead5c7e9e483) : ℤ)
  nUb := 0x9e430e42319bfc90de8c05d23000

private lemma cert36_ok : checkFiveDCert cert36 = true := by decide +kernel

private theorem smallK_36_le_620 {n : ℕ} (hn : 36 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 36 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (36 : ℝ) ^ 7 * Real.log 36 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert36 cert36_ok hn hp hn_ub

/-- For $15 \le k \le 36$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_15_to_36_le_620 {k n : ℕ} (hk_lo : 15 ≤ k) (hk_hi : k ≤ 36) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 := by
  interval_cases k
  · exact smallK_15_le_620 hn hp hn_ub
  · exact smallK_16_le_620 hn hp hn_ub
  · exact smallK_17_le_620 hn hp hn_ub
  · exact smallK_18_le_620 hn hp hn_ub
  · exact smallK_19_le_620 hn hp hn_ub
  · exact smallK_20_le_620 hn hp hn_ub
  · exact smallK_21_le_620 hn hp hn_ub
  · exact smallK_22_le_620 hn hp hn_ub
  · exact smallK_23_le_620 hn hp hn_ub
  · exact smallK_24_le_620 hn hp hn_ub
  · exact smallK_25_le_620 hn hp hn_ub
  · exact smallK_26_le_620 hn hp hn_ub
  · exact smallK_27_le_620 hn hp hn_ub
  · exact smallK_28_le_620 hn hp hn_ub
  · exact smallK_29_le_620 hn hp hn_ub
  · exact smallK_30_le_620 hn hp hn_ub
  · exact smallK_31_le_620 hn hp hn_ub
  · exact smallK_32_le_620 hn hp hn_ub
  · exact smallK_33_le_620 hn hp hn_ub
  · exact smallK_34_le_620 hn hp hn_ub
  · exact smallK_35_le_620 hn hp hn_ub
  · exact smallK_36_le_620 hn hp hn_ub

end Papers.arxiv_2311_13047
