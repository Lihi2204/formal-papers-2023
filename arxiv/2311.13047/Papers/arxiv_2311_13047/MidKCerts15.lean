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
import Papers.arxiv_2311_13047.SmallKBatch
import Papers.arxiv_2311_13047.SmallKCore

/-!
# Certified 5D LLL Bounds ($n \le 620$) for $479 \le k \le 508$

Verifies 5-dimensional inhomogeneous LLL certificates for $479 \le k \le 508$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_479_508 : List FiveDCert := [
  { k := 479, b := 720, Q := 738, N := 1,
    uLo :=
      0x7 * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8 * radix256 +
        0x3,
    w0 :=
      -(((0x250f165561c26bde * radix256 +
            0x4d62be358d6a739f20e0f56fbbf89c05dbdccd4f7a8bd63d0392ddf2cb38ef0b) * radix256 +
          0x31c38e91f0e9c7fd9e5c02825a91d9ff7e6f36fb6a393abcfa878fb8b1a51711) : ℤ),
    w1 :=
      -(((0x3abcad71c0c7648c * radix256 +
            0x8cf01f6ad96927d1115e4decb09015a91bb4ccd281a3c9130d1b8a5fa91a0c22) * radix256 +
          0x52b337a8f464f91543b25ecdb1c5d60369fdfb0ddb8ee3c971fff797bafa4086) : ℤ),
    w2 :=
      -(((0x560c559b5dd75f03 * radix256 +
            0x6b852ee459eabc361c46e08187b752269db2368e2383f33ffb570ca30776ca98) * radix256 +
          0x4acdfcf5343b9405681299aecf67945aa0b958de0da9415d8038dc0314ffbc73) : ℤ),
    w3 :=
      -(((0x68099efdcbac133f * radix256 +
            0x35089c8aea32d62fa0477c0310ddee0f0b3483bca0c7f0a84a49584286e9682a) * radix256 +
          0xf62b96720d27f26679fef5db5cdba2eebd264561072212e9af76d73f03f81108) : ℤ),
    w4 :=
      -(((0x250f165561c26bde * radix256 +
            0x4d62be358d6a739f20e0f56fbbf89c05dbdccd4f7a8bd63d0392ddf2cb38ef0b) * radix256 +
          0x31c38e91f0e9c7fd9e5c02825a91d9ff7e6f36fb34c24177a6cff592ea798e48) : ℤ),
    q :=
      (((0x15ad971c5f04f8ae * radix256 +
           0x3f8d61354bfeb431f07d587cf49779a33fd7ff830717f2d60988ac6cdde11d17) * radix256 +
         0x20efa917037b3117a5565c4b5733fc03eb8ec475fe31cc2258aac2368db9da62) : ℤ),
    nUb := (0xdb4a0afda97e32b33927f1e0049e53e8b10 : ℤ) },
  { k := 480, b := 720, Q := 738, N := 1,
    uLo :=
      0x3 * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4 * radix256 +
        0x3,
    w0 :=
      -(((0x11e4e2f5629a2450 * radix256 +
            0x3d242616ecf07ae3c0888b9bb6b5515ec24f2bcce8bbe4954bdf01dcd5a1e7df) * radix256 +
          0x543ef547742b0ee708605e966c0bd67b54b5b701e030a2874fd4f17815f3feb1) : ℤ),
    w1 :=
      -(((0x1c5c888db9a5ad0b * radix256 +
            0xf5c007409664342bb10d4ad8f911e2c36d67fa09ae3c909e61743ff1b4005d69) * radix256 +
          0x860c94148e1c0c81e3c1f62f523b077fa62a4960cecdb199623f4252acf1453b) : ℤ),
    w2 :=
      -(((0x298c7d3bed98a1b7 * radix256 +
            0xe0c64547ac02af6ed7eaf882a9544213b760a5337a65f7dd2504afd5898fe926) * radix256 +
          0x9412a99416ebcc7c0c05d584b35f3738320bf1c8e8bb6cb38ab6f9b44c04a606) : ℤ),
    w3 :=
      -(((0x323c2ca6f50cfde2 * radix256 +
            0x4211b434de708b2eb709d6f5845dfa1925dc64cf8d352e2344ff53f7bcf1182c) * radix256 +
          0xdac39d9632b61c9f249996ef51c5488b6902dd9d1b964e1669d93126c8c28d2e) : ℤ),
    w4 :=
      -(((0x11e4e2f5629a2450 * radix256 +
            0x3d242616ecf07ae3c0888b9bb6b5515ec24f2bcce8bbe4954bdf01dcd5a1e7df) * radix256 +
          0x543ef547742b0ee708605e966c0bd67b54b5b701d3483945959bd807b3e6a1d3) : ℤ),
    q :=
      (((0xa77a598570b88bb * radix256 +
           0xb89be129a973b947f084bf3d425c9164ab18ce3cc580ac0915953e14de5e758a) * radix256 +
         0x31cd9ecd19f0fd9adb619798e62f31045174927704441f608af4c836e096e36f) : ℤ),
    nUb := (0xde839681ef0d8e42516151ab08000000000 : ℤ) },
  { k := 481, b := 720, Q := 738, N := 1,
    uLo :=
      0x1 * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2 * radix256 +
        0x3,
    w0 :=
      (((0x2c46f6a206297d8 * radix256 +
           0xaa3467e8e528e0405863dbf20d717f98c00320043af449360b58b9fcfcfe47f8) * radix256 +
         0xc8cb6810a77d6136b297ec792beb13c15b6b43afbbaa78b8cea48430e159a0a9) : ℤ),
    w1 :=
      (((0x462d7df089ac500 * radix256 +
           0x62192bc81c1e7f48d858cc9009053c2dfc87590d31f7365dcfe924af0d6d52a2) * radix256 +
         0x38aa55bf9b7b28d5803d9e199f3ff103650331c1542b8ba4e293435b4ceda8f8) : ℤ),
    w2 :=
      (((0x66cef851a39df3a * radix256 +
           0xbab5602b8067e0cce9328958a1d4ebc29e01b3831ab3e5f69067fde344acc38b) * radix256 +
         0x8c7776b2cb2b916bba92b9ba80871200e047aeebf7b60ad6b8ee0ec52a85c751) : ℤ),
    w3 :=
      (((0x7c4d43ebffed986 * radix256 +
           0xa4eba22c1c300bcf5eca5dc6cfd16eeda0f3f5a6dfa5d927b89b50cc76b1b40e) * radix256 +
         0x4fa7d698cd8696de167db16ec657efa45b74644ef34e5f89c37b3bb9e5c87f93) : ℤ),
    w4 :=
      (((0x2c46f6a206297d8 * radix256 +
           0xaa3467e8e528e0405863dbf20d717f98c00320043af449360b58b9fcfcfe47f8) * radix256 +
         0xc8cb6810a77d6136b297ec792beb13c15b6b43afbaaaf523d0b3410279c369c8) : ℤ),
    q :=
      -(((0x19e6874e8382d27 * radix256 +
            0xb7e4c3df36f59f087ff4f09dfb93bc953c843908f702ed27c4906ab2106f0aa9) * radix256 +
          0x6fdeedaef3fdc79ecda5b1a07354dd420997ee1376431ad6e5b5b1eec5c7fa58) : ℤ),
    nUb := (0xe1c78458201519b2f5b279ede8a5e0e90f0 : ℤ) },
  { k := 482, b := 725, Q := 743, N := 1,
    uLo :=
      0x1f * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20 * radix256 +
        0x3,
    w0 :=
      (((0xa632364a747c40c0 * radix256 +
           0xaa13076128a46e19145c4f1843c8c0ab22ffbf5193b155f497a04e9eb652e124) * radix256 +
         0x8c53de5d15eac0504e12dd800566cbb7685d3c860b1ef4da91b1ac931529e291) : ℤ),
    w1 :=
      (((0x1076a26934050174a * radix256 +
           0x69f865f1da4fa60a8366db9f4ef8a34b3df8444458edb27000542af6595fe317) * radix256 +
         0x9780ff234050c8496eb362963cf790b147bf0c2d3f6338191e7736dc96b93143) : ℤ),
    w2 :=
      (((0x181e53ec1cdcb3668 * radix256 +
           0xd2ccf71578158d2f964e7b37d6689b8045ece96a2fb9513a805f1b998db244fc) * radix256 +
         0xbca6d9e19258d6ce9060df973492fbbe25544240ebceed03c8a1029f80ea8bab) : ℤ),
    w3 :=
      (((0x1d2925160908b564c * radix256 +
           0x5f77383eb8c4d997e7b9f608d3d5f02f88e26e84d338becdb8d3b0da9038a53b) * radix256 +
         0xe1565b83bc48cf4db450f5293058b2265bacbe4f4d75b56bee4e13b3c2de1421) : ℤ),
    w4 :=
      (((0xa632364a747c40c0 * radix256 +
           0xaa13076128a46e19145c4f1843c8c0ab22ffbf5193b155f497a04e9eb652e124) * radix256 +
         0x8c53de5d15eac0504e12dd800566cbb7685d3c85ed264e291251260abdf50103) : ℤ),
    q :=
      -(((0x6137f048cbd3d689 * radix256 +
            0xbfe55e90b1ab37f16f0a8c870b2fe2a01af884f2c53c5c7b68b3dc57a30d01f3) * radix256 +
          0xb2d20c62a6607f920a085163790c4f9df61cfdf5c7f43278ca19d14e7a4986d) : ℤ),
    nUb := (0xe515f04eaaf5320be2e92f276e2cd9cf800 : ℤ) },
  { k := 483, b := 720, Q := 738, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5144202dbcc38168 * radix256 +
           0x1f3629077f100660bcdd208108acfc621dd0cea1d27fa16e9afc7e0d84d5d9fe) * radix256 +
         0xf14ac826605029e2359645764f71f1e5a5c19b594814d5521ecb4092b91eafc9) : ℤ),
    w1 :=
      (((0x80cdc253d1509343 * radix256 +
           0x18a28e8a01ebb9311bfea071b3ed8e1b8d3e0a97642ca072eb5b3bd0776bc72) * radix256 +
         0x3fa65d7bb5dfc38b1841d27ac88617d7c466aa9f1fcfa87076e34f6b730e3136) : ℤ),
    w2 :=
      (((0xbcb1af172f2ef985 * radix256 +
           0xcf10f360d6ecc95afb07cf73837fcb4da03e1276e4d176e124e7d733d922c778) * radix256 +
         0x83936a9ed6b07ce23d07be90e4c6cae6e7876e255e1af9d37abe2b1975de15a4) : ℤ),
    w3 :=
      (((0xe424908ead998104 * radix256 +
           0xb06e81e6285d62a93ae9211cffb9201d7bfc9658f994513645aaf4641d190ba0) * radix256 +
         0x8b89fce99c0136f51fad94da61c98108a8036bd5ef35566c0396719f94a29d6b) : ℤ),
    w4 :=
      (((0x5144202dbcc38168 * radix256 +
           0x1f3629077f100660bcdd208108acfc621dd0cea1d27fa16e9afc7e0d84d5d9fe) * radix256 +
         0xf14ac826605029e2359645764f71f1e5a5c19b5940c0f52d5c77cbd9fdbc58fa) : ℤ),
    q :=
      -(((0x2f89a226148d11da * radix256 +
            0xe253ffe1210eb53254e2c9861291dc7f9b031207a3c3289893b935af82a0e273) * radix256 +
          0x4e5b9555558f99a8e2ab8d04791425f21ea50f5399e1ad788b7537088f3e7f6c) : ℤ),
    nUb := (0xe86ef66f6f9d06771432114554cff997650 : ℤ) },
  { k := 484, b := 725, Q := 743, N := 1,
    uLo :=
      0x7 * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8 * radix256 +
        0x3,
    w0 :=
      (((0x54ee161cb7b8bf58 * radix256 +
           0x8adcde59a99467b8577f2e973b1bc449052ef0afc131b485fca3d091317d0725) * radix256 +
         0x9b091636b59a966e187c9809b5f4d9d1c29ba12cc30a1f8872e66c005c0b32c8) : ℤ),
    w1 :=
      (((0x869c643f6eff8407 * radix256 +
           0x686e3d093a30ea7771a6f19833b9ca698524639ae2aae868d19e773951e926a5) * radix256 +
         0x57daa1a78a7104be5671901b747178d98358618e1f938fa8a793e77123ab000d) : ℤ),
    w2 :=
      (((0xc5338faa9e9c3ce3 * radix256 +
           0x3bc03b4a128c3d49b46abc452e8d032a5aed6f34ae7da595b774465b48f7d84) * radix256 +
         0x39136f42bba859ec535921064fcc30d73dccd41b8db3f3304de2d7860b0c7607) : ℤ),
    w3 :=
      (((0xee6dc0d1e2f1d547 * radix256 +
           0xaf08b658906776eeacd0d4ebd41cd0120ce5d82bd9a46d977328bc76731f999b) * radix256 +
         0x55cc5e9a2047985894a3604ece8f311db3a952795e405effeab7a2142e3b76b6) : ℤ),
    w4 :=
      (((0x54ee161cb7b8bf58 * radix256 +
           0x8adcde59a99467b8577f2e973b1bc449052ef0afc131b485fca3d091317d0725) * radix256 +
         0x9b091636b59a966e187c9809b5f4d9d1c29ba12cbf35e5ee743804baa3ef25cc) : ℤ),
    q :=
      -(((0x31ae4e22b746c4ae * radix256 +
            0xdd915eaf909c82bf1a27c300f89e06207ff572eb217933e2d4faa6a8206c1f7f) * radix256 +
          0xbcd18b70d4d66e503df4f811be7c9f07c0bcc06890d72633b97c74f38466e614) : ℤ),
    nUb := (0xebd2b3001ea68c02fac355d4c600c9c0000 : ℤ) },
  { k := 485, b := 720, Q := 738, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x54ee161cb7b8bf58 * radix256 +
            0x8adcde59a99467b8577f2e973b1bc449052ef0afc131b485fca3d091317d0725) * radix256 +
          0x9b091636b59a966e187c9809b5f4d9d1c29ba12cc30a1f8872e66c005c0b32c8) : ℤ),
    w1 :=
      -(((0x869c643f6eff8407 * radix256 +
            0x686e3d093a30ea7771a6f19833b9ca698524639ae2aae868d19e773951e926a5) * radix256 +
          0x57daa1a78a7104be5671901b747178d98358618e1f938fa8a793e77123ab000d) : ℤ),
    w2 :=
      -(((0xc5338faa9e9c3ce3 * radix256 +
            0x3bc03b4a128c3d49b46abc452e8d032a5aed6f34ae7da595b774465b48f7d84) * radix256 +
          0x39136f42bba859ec535921064fcc30d73dccd41b8db3f3304de2d7860b0c7607) : ℤ),
    w3 :=
      -(((0xee6dc0d1e2f1d547 * radix256 +
            0xaf08b658906776eeacd0d4ebd41cd0120ce5d82bd9a46d977328bc76731f999b) * radix256 +
          0x55cc5e9a2047985894a3604ece8f311db3a952795e405effeab7a2142e3b76b6) : ℤ),
    w4 :=
      -(((0x54ee161cb7b8bf58 * radix256 +
            0x8adcde59a99467b8577f2e973b1bc449052ef0afc131b485fca3d091317d0725) * radix256 +
          0x9b091636b59a966e187c9809b5f4d9d1c29ba12cc12002bb738f385d7ffd2c4a) : ℤ),
    q :=
      (((0x31ae4e22b746c4ae * radix256 +
           0xdd915eaf909c82bf1a27c300f89e06207ff572eb217933e2d4faa6a8206c1f7f) * radix256 +
         0xbcd18b70d4d66e503df4f811be7c9f07c0bcc064f89a67f6f66c2bd50211602a) : ℤ),
    nUb := (0xef41428298d7ae7849554311509d76f7230 : ℤ) },
  { k := 486, b := 720, Q := 738, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x567a9dfe03aa0710 * radix256 +
           0xa2fc4eda2450fd81d577c11488ae8f29457ef20f280f28faad2a881300318b7d) * radix256 +
         0x274f8f42d4fdfa3d505837ff463d67f4f2b715c62141da322f834d008796c8e4) : ℤ),
    w1 :=
      (((0x8910e0c564ba67d9 * radix256 +
           0x695ee319df996176f9335bda8d21a29ca24ebc871e284d4244bc6355038a81cd) * radix256 +
         0xb18499f2bf98d97630591c2d15dd8dcd7ff7af0ba8cc2191e24441d3d491efcf) : ℤ),
    w2 :=
      (((0xc8cc46f3e8c5679e * radix256 +
           0xda834d47df2c5b7c74b817ed1b483f4fec681d0ecd51e8bc439d8a2fc50ce7ca) * radix256 +
         0xad0aeefa7c6b0b219e991136d79721f80734e5983d40272133f66a3a075a4563) : ℤ),
    w3 :=
      (((0xf2c6f4b22e2c9da7 * radix256 +
           0xe8e68bc1a8f64101baa43dcc0356b676173a6a165d3e8ec34f7d6c73a203f990) * radix256 +
         0xfa187874ca41532eccd2aae2a7a1136f84fdeebf19f43d455a5b2017d9a881af) : ℤ),
    w4 :=
      (((0x567a9dfe03aa0710 * radix256 +
           0xa2fc4eda2450fd81d577c11488ae8f29457ef20f280f28faad2a881300318b7d) * radix256 +
         0x274f8f42d4fdfa3d505837ff463d67f4f2b715c6204853a650a166720279d303) : ℤ),
    q :=
      -(((0x329642c7611060c8 * radix256 +
            0xc662943fbb4863f523bb9ac6047313735ccfca77f61924479791db420358f650) * radix256 +
          0x8a350aafea9adf38e000e42dcfa025d88d4099475ef97af7cb8d8d6ccb5d07af) : ℤ),
    nUb := (0xf2bac1b54f08f4096a05874f1f2cb8ba800 : ℤ) },
  { k := 487, b := 720, Q := 738, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x8df2c9d78734ec38 * radix256 +
            0xbcf143bc411d0e97f2771ef9ebacce7b03416b59a10a00a3e72e30aa250f1c94) * radix256 +
          0xeb7de906430e22ddd1e0fa07831090cfb2813945721893a45d5d99f71790b9df) : ℤ),
    w1 :=
      -(((0xe0fb9df429bef62d * radix256 +
            0xfef391872ffe3427dbc7d8320f0aaef294e4499c8ef64b6482f84b20a3ddd4c8) * radix256 +
          0x5aa25b9e3261317b12eb503118ced834d4d77c546e088c8da12f5e850e1dab94) : ℤ),
    w2 :=
      -(((0x149980dc7712b24ec * radix256 +
            0x4f7a9101245a9640f8ffad7bd4ef092052ce4cce6d157d603254b0a66475ce49) * radix256 +
          0xf7fa81d649104a6d5acdad6c56b362c73b09c5632bd1bb611c2183885fbdba0c) : ℤ),
    w3 :=
      -(((0x18e7fe069061993f2 * radix256 +
            0x11bf98c48ebc20c18570692c6d5d830d023ce35e64b4aa9ce7af2efedf42714e) * radix256 +
          0xcc80baf5e10cf1baff5944b47e847833d66f73114f9e63a33261d3e84511a080) : ℤ),
    w4 :=
      -(((0x8df2c9d78734ec38 * radix256 +
            0xbcf143bc411d0e97f2771ef9ebacce7b03416b59a10a00a3e72e30aa250f1c94) * radix256 +
          0xeb7de906430e22ddd1e0fa07831090cfb2813945714bc9da27b20f4435f593c4) : ℤ),
    q :=
      (((0x5308d41ca28a09f5 * radix256 +
           0x42024dcaeee1258fe950b938235de07791a2de42edec4ac09bca1a767eceb833) * radix256 +
         0x6f247297ef530e9d410a562995be4765225643107fa601bd8a965b37c0f31628) : ℤ),
    nUb := (0xf63f4d93a271c9a0b542883d2a875d64390 : ℤ) },
  { k := 488, b := 720, Q := 738, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x614abcc561be9f02 * radix256 +
           0xeca9fcbeefffd86a1d39285ee564143237e7d1f5208c4502ab972ed4258ed827) * radix256 +
         0x1e6dc19dddcc1c569e65f5ef839f3bbbc2c48becc5095d75edf0257d91c8feda) : ℤ),
    w1 :=
      (((0x9a343ea97831c381 * radix256 +
           0x69d1fb782664a7e4b94e8522581c2176f6b2ed6b8280e343f331dacc096711cf) * radix256 +
         0xc4c45c7e4f978304b8ca10e32b554163375108ebf627b1840fa7f5227e399d8e) : ℤ),
    w2 :=
      (((0xe1e7a73e0a509474 * radix256 +
           0xef19159087d0397da6969c95806c3b557165af7403f60aa051d52a4e100cefed) * radix256 +
         0x5c389c2549c7bb7de5269970fec2e3d4ab8e7731b38699f5396c186701241d29) : ℤ),
    w3 :=
      (((0x111220d4274195d31 * radix256 +
           0x386f3186e06a98309d2347e07c5543f6beaf516ff724366fbd8c7852e51ff1e0) * radix256 +
         0x7b04f4b4f2a508290590da0e569ae2b5454beb1435bfb1f873f03c6e2102b8d9) : ℤ),
    w4 :=
      (((0x614abcc561be9f02 * radix256 +
           0xeca9fcbeefffd86a1d39285ee564143237e7d1f5208c4502ab972ed4258ed827) * radix256 +
         0x1e6dc19dddcc1c569e65f5ef839f3bbbc2c48becc4c32f0c22c557e48330efff) : ℤ),
    q :=
      -(((0x38e981e41673247e * radix256 +
            0x7d27feb93664cf7a9c155cc372b80d44becb1b7661f49e41479aabf7e3d839a8) * radix256 +
          0xa6569ae071cb66ae1a641af3a7b605a7748c7cffb6430c17e6968658f194cd82) : ℤ),
    nUb := (0xf9cf0356455aad92805bc57c27576000000 : ℤ) },
  { k := 489, b := 720, Q := 738, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x475b69e9ca6435a7 * radix256 +
           0x4e8989ea14a1594f1828794435e6900ad4975030b208f472d9bd3565911c324d) * radix256 +
         0x1bcd97be497845025cdafa8ee4a2afeaf58b9b60a11ff502aa9d61905e6c09ac) : ℤ),
    w1 :=
      (((0x71192a6dbed714b6 * radix256 +
           0xa09a29078b9b3fcf14be586694a40345faf0d0794065d02c2d0683921da7df4a) * radix256 +
         0xfabdff105b7fdb5d7d9f5c2ad3c3d02c6bfc9c8e55c5533f054a8311b934cd27) : ℤ),
    w2 :=
      (((0xa5af9f0368fcbb73 * radix256 +
           0x3de7b936cc27a0c496734ba34f1057a9260bc3d00255f21b5d5f0ca2e194cb7a) * radix256 +
         0xd78f1790b6b20b6a4a349054f0478656905dbacf73b67324506f82a6cec6028e) : ℤ),
    w3 :=
      (((0xc8531d23fa926ba7 * radix256 +
           0x44e464e51af43141d0f4550041d78f90f431ac9b2960662b8a83d34f09416b19) * radix256 +
         0x3beb73f76df69bb7054a61b48213e5f4abff8280ea336cf23d9b170bfb4435f1) : ℤ),
    w4 :=
      (((0x475b69e9ca6435a7 * radix256 +
           0x4e8989ea14a1594f1828794435e6900ad4975030b208f472d9bd3565911c324d) * radix256 +
         0x1bcd97be497845025cdafa8ee4a2afeaf58b9b60a106386f01a1a92a94f198d8) : ℤ),
    q :=
      -(((0x29bdc083f472df0f * radix256 +
            0x52109f1d76f9e67ffc95df225ebd733b265980488e5cdbb953494e2c8c8bacfd) * radix256 +
          0xdef067521207965b20c4619bef2120417671012de59286f199350301b4e1ebd6) : ℤ),
    nUb := (0xfd6a00739c356e781a546a06ecd46d46170 : ℤ) },
  { k := 490, b := 725, Q := 743, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x49e4f70a2ac4e1bcb * radix256 +
           0xd768c62d206ea08d558fa32ed990e894aa3b992f508d371e086d431f89cfbbf5) * radix256 +
         0x9c3183a2aa8386aec39e49548ec5b54dfb70da6d8173d088b898c75d8d6927d5) : ℤ),
    w1 :=
      (((0x751eae1e5b0d0127b * radix256 +
           0x62af57ef54509e20cccc02482109541f16e8c1dbf824fb9df8841966fb509b15) * radix256 +
         0xbde8e7c152209cae71c092774be75f427b708d872a669f2fa70cfc0c975228c5) : ℤ),
    w2 :=
      (((0xab93d51ec7b3f83f0 * radix256 +
           0x16b6dd11f64e3e40bbdbc5f8809ead2af8bf9d21aaaf368dcada46c57afbcc57) * radix256 +
         0x9d0bcff87371df8f8ed0ce4c2356ed405f65196acb77763736d3a181b214c9b0) : ℤ),
    w3 :=
      (((0xcf72a28241015716e * radix256 +
           0x85dd676ab1bdeb3bf3b8417be84a28b541d88ba2206685ebe46745c7e4879677) * radix256 +
         0xa18ec1c438773396f5ed871bc27f0699072ab1f5fea3dbfb6f8dc11f193f685f) : ℤ),
    w4 :=
      (((0x49e4f70a2ac4e1bcb * radix256 +
           0xd768c62d206ea08d558fa32ed990e894aa3b992f508d371e086d431f89cfbbf5) * radix256 +
         0x9c3183a2aa8386aec39e49548ec5b54dfb70da6d809e99b5fc560f504b7c5a0b) : ℤ),
    q :=
      -(((0x2b39b71430481f6af * radix256 +
            0x8b4691c233e1fd93773c5f1947786b8a6cad28aca797c47ff016d6477180df20) * radix256 +
          0x21b7641ea79d15ffae224922bd21a9f47fffb31b3f1c3e178ee225f04a025abd) : ℤ),
    nUb := (0x1011062a01f1bb3f8cd9527e91325bd19800 : ℤ) },
  { k := 491, b := 725, Q := 743, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x49e4f70a2ac4e1bcb * radix256 +
           0xd768c62d206ea08d558fa32ed990e894aa3b992f508d371e086d431f89cfbbf5) * radix256 +
         0x9c3183a2aa8386aec39e49548ec5b54dfb70da6d8173d088b898c75d8d6927d5) : ℤ),
    w1 :=
      (((0x751eae1e5b0d0127b * radix256 +
           0x62af57ef54509e20cccc02482109541f16e8c1dbf824fb9df8841966fb509b15) * radix256 +
         0xbde8e7c152209cae71c092774be75f427b708d872a669f2fa70cfc0c975228c5) : ℤ),
    w2 :=
      (((0xab93d51ec7b3f83f0 * radix256 +
           0x16b6dd11f64e3e40bbdbc5f8809ead2af8bf9d21aaaf368dcada46c57afbcc57) * radix256 +
         0x9d0bcff87371df8f8ed0ce4c2356ed405f65196acb77763736d3a181b214c9b0) : ℤ),
    w3 :=
      (((0xcf72a28241015716e * radix256 +
           0x85dd676ab1bdeb3bf3b8417be84a28b541d88ba2206685ebe46745c7e4879677) * radix256 +
         0xa18ec1c438773396f5ed871bc27f0699072ab1f5fea3dbfb6f8dc11f193f685f) : ℤ),
    w4 :=
      (((0x49e4f70a2ac4e1bcb * radix256 +
           0xd768c62d206ea08d558fa32ed990e894aa3b992f508d371e086d431f89cfbbf5) * radix256 +
         0x9c3183a2aa8386aec39e49548ec5b54dfb70da6d8109351f5a776b56ec72c0f0) : ℤ),
    q :=
      -(((0x2b39b71430481f6af * radix256 +
            0x8b4691c233e1fd93773c5f1947786b8a6cad28aca797c47ff016d6477180df20) * radix256 +
          0x21b7641ea79d15ffae224922bd21a9f47fffb31a747221c89ccc89564aec14bb) : ℤ),
    nUb := (0x104c247cebbb40745fd1a79c087d125e6ad0 : ℤ) },
  { k := 492, b := 725, Q := 743, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x1e0751cc022c93f94 * radix256 +
            0xdde871898e70fc1d6d71dcb7d2efb4a1a1e6edef602a32565ca36063eb43554) * radix256 +
          0x5bcb6ecfd587b112fe1b1a99573c3019f008a2ec5e56252ddbb7f905bfdc27f5) : ℤ),
    w1 :=
      -(((0x2f981cf8a3ec6d674 * radix256 +
            0xda3c3019565ff0ca8d2298eb633e688290d0ceb71732cfa6466d97f16ebf132d) * radix256 +
          0xc9d9fa7bf25a9959f637dd7600cadb777ed5e4eaf91cb0a20549a59b8ce21663) : ℤ),
    w2 :=
      -(((0x45b96735e21b0ee9a * radix256 +
            0x83f36731baa3f82c6c96ed3d4a3d3c84359d6df909312ece98777062bf3684ba) * radix256 +
          0x9de91411c0dac52e30db193ee5562ea0f28f9f9b6e76aedb41c2cda245c0c5d1) : ℤ),
    w3 :=
      -(((0x544d08c733aa90759 * radix256 +
            0xed249be1aae9d8114d29afe4d3c3f6b8cee991c1388222671610f38db3e3017f) * radix256 +
          0x2f09e0d68237c64c337b4114f451a3192f0d85992c12408db95c6b8abdcf7cb6) : ℤ),
    w4 :=
      -(((0x1e0751cc022c93f94 * radix256 +
            0xdde871898e70fc1d6d71dcb7d2efb4a1a1e6edef602a32565ca36063eb43554) * radix256 +
          0x5bcb6ecfd587b112fe1b1a99573c3019f008a2ec5e407bf3443b1bfb534647a2) : ℤ),
    q :=
      (((0x1190cb2ca1bfd96e0 * radix256 +
           0xcc5da900bd78e108b64b7b1fe60f6d3876b25fd821302c80e0a361eb300addd9) * radix256 +
         0x6e0e8bac1cd2e846f81cc2dca98eab5d8ecd41fec4353d31416723862a5e0286) : ℤ),
    nUb := (0x1087fce31377d910f73bc6586d69f4f40000 : ℤ) },
  { k := 493, b := 725, Q := 743, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x3c0ea398045927f28 * radix256 +
            0x1bbd0e3131ce1f83adae3b96fa5df694343cddbdec05464acb946c0c7d686aa8) * radix256 +
          0xb796dd9fab0f6225fc363532ae786033e01145d8bcac4a5bb76ff20b7fb84fea) : ℤ),
    w1 :=
      -(((0x5f3039f147d8dace9 * radix256 +
            0xb4786032acbfe1951a4531d6c67cd10521a19d6e2e659f4c8cdb2fe2dd7e265b) * radix256 +
          0x93b3f4f7e4b532b3ec6fbaec0195b6eefdabc9d5f23961440a934b3719c42cc6) : ℤ),
    w2 :=
      -(((0x8b72ce6bc4361dd35 * radix256 +
            0x7e6ce637547f058d92dda7a947a79086b3adbf212625d9d30eee0c57e6d0975) * radix256 +
          0x3bd2282381b58a5c61b6327dcaac5d41e51f3f36dced5db683859b448b818ba2) : ℤ),
    w3 :=
      -(((0xa89a118e675520eb3 * radix256 +
            0xda4937c355d3b0229a535fc9a787ed719dd32382710444ce2c21e71b67c602fe) * radix256 +
          0x5e13c1ad046f8c9866f68229e8a346325e1b0b325824811b72b8d7157b9ef96c) : ℤ),
    w4 :=
      -(((0x3c0ea398045927f28 * radix256 +
            0x1bbd0e3131ce1f83adae3b96fa5df694343cddbdec05464acb946c0c7d686aa8) * radix256 +
          0xb796dd9fab0f6225fc363532ae786033e01145d8bc96a1211ff3150113226f97) : ℤ),
    q :=
      (((0x23219659437fb2dc1 * radix256 +
           0x98bb52017af1c2116c96f63fcc1eda70ed64bfb042605901c146c3d66015bbb2) * radix256 +
         0xdc1d175839a5d08df03985b9531d56bb1d9a83fd5f1171e00275ad2663f9d147) : ℤ),
    nUb := (0x10c4914389282c2b4fc2cdc1ee55ce9156b0 : ℤ) },
  { k := 494, b := 725, Q := 743, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x781d473008b24fe50 * radix256 +
            0x377a1c62639c3f075b5c772df4bbed286879bb7bd80a8c959728d818fad0d551) * radix256 +
          0x6f2dbb3f561ec44bf86c6a655cf0c067c0228bb1795894b76edfe416ff709fd4) : ℤ),
    w1 :=
      -(((0xbe6073e28fb1b59d3 * radix256 +
            0x68f0c065597fc32a348a63ad8cf9a20a43433adc5ccb3e9919b65fc5bafc4cb7) * radix256 +
          0x2767e9efc96a6567d8df75d8032b6dddfb5793abe472c2881526966e3388598c) : ℤ),
    w2 :=
      -(((0x116e59cd7886c3ba6a * radix256 +
            0xfcd9cc6ea8fe0b1b25bb4f528f4f210d675b7e424c4bb3a61ddc18afcda12ea) * radix256 +
          0x77a45047036b14b8c36c64fb9558ba83ca3e7e6db9dabb6d070b368917031744) : ℤ),
    w3 :=
      -(((0x15134231cceaa41d67 * radix256 +
            0xb4926f86aba7604534a6bf934f0fdae33ba64704e208899c5843ce36cf8c05fc) * radix256 +
          0xbc27835a08df1930cded0453d1468c64bc361664b0490236e571ae2af73df2d8) : ℤ),
    w4 :=
      -(((0x781d473008b24fe50 * radix256 +
            0x377a1c62639c3f075b5c772df4bbed286879bb7bd80a8c959728d818fad0d551) * radix256 +
          0x6f2dbb3f561ec44bf86c6a655cf0c067c0228bb17942eb7cd763070c92dabf81) : ℤ),
    q :=
      (((0x46432cb286ff65b83 * radix256 +
           0x3176a402f5e38422d92dec7f983db4e1dac97f6084c0b203828d87acc02b7765) * radix256 +
         0xb83a2eb0734ba11be0730b72a63aad763b3507fa94b43202ed15e35c6a9b8e76) : ℤ),
    nUb := (0x1101e38956a73207a5849d123e0e0cce4800 : ℤ) },
  { k := 495, b := 725, Q := 743, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x3cdd06a39bfbc25e0 * radix256 +
            0x7bbf2212dbc161f204cb800cdc8e3ce76971c42a99d92350a567db43597fe17) * radix256 +
          0xddc7a65965f22f8dc382a86cb26a585bf0dcef88757d619dcf2978a12692910f) : ℤ),
    w1 :=
      -(((0x607757820c3d161a4 * radix256 +
            0x2985e00af730ce2ac9639a11abfed867726fa6da3f09ae5a8298cbefdb7e4ea4) * radix256 +
          0x5295d832630c6a14b8a69ad434afa3295b9f1fa030b7258bd9074fe0845b5b9f) : ℤ),
    w2 :=
      -(((0x8d520598d4ea3e293 * radix256 +
            0x88a03fc05c8d03e6666bd7cc7b8563309ddf81a519b23a5186e9f7428747c57) * radix256 +
          0x65517f5f87ab8046090e0df9cd3fb08954578f99858169e602bc08af18278c2c) : ℤ),
    w3 :=
      -(((0xaadd7847dba4c3fb2 * radix256 +
            0x5c06d011f15226d67a3981e0d1c9f3797e9acb7f6072dbd3d3070c125be337ce) * radix256 +
          0xbe81e8b53c836a9fb2908d4b42d3cff6424399d57bfb76e4ce8692810aecc594) : ℤ),
    w4 :=
      -(((0x3cdd06a39bfbc25e0 * radix256 +
            0x7bbf2212dbc161f204cb800cdc8e3ce76971c42a99d92350a567db43597fe17) * radix256 +
          0xddc7a65965f22f8dc382a86cb26a585bf0dcef887577e4b31b90a5f376165d4a) : ℤ),
    q :=
      (((0x239a50de704153bc4 * radix256 +
           0x21c9ede9c974b80ba916e210de35f498fbd88a97956c1c2578424e3ba5e6508c) * radix256 +
         0x74ce31d8fd1a3a86f523f26782454acd6ac23017c5c97f9bab4df42d02246baf) : ℤ),
    nUb := (0x113ff5a385e246282ae60267619beee3e410 : ℤ) },
  { k := 496, b := 725, Q := 743, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x80000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0xd580dd26e5fcbab8 * radix256 +
           0xdba70d128d81229ffc0a35c30eeb53b3543ce0465aa255b3ccb84cdd118fd898) * radix256 +
         0xa7c4c2820260e2576870f25c9a301b6500b4c6566a10d8825f64cf4ea173c8a8) : ℤ),
    w1 :=
      (((0x152651463d934c5a1 * radix256 +
           0x75860f05b815cd9b241a40893f11f0e74234eca82e55c144993962f52f450fba) * radix256 +
         0x22aacf17261dc2c38bb5699048e93b6c50fb303fe825a807006d7b072b4daaef) : ℤ),
    w2 :=
      (((0x1efbd4ecc975a9728 * radix256 +
           0x38820a7d8e77c94b0de77c2075846b0dbf532149ecffefd2702c7b1d3521dc21) * radix256 +
         0xb81f032424585064083ba413a18abedac65cab5d5d5e3b953c721f9369b38649) : ℤ),
    w3 :=
      (((0x2576137402f479af5 * radix256 +
           0x2737f26b08591de29cbd60a5ae37f3f841cd003e9ca92921120b80161a6c8d) * radix256 +
         0x707fbad850613fa5366df0b14cc31045a24f799ae30d644e3687e14c43867022) : ℤ),
    w4 :=
      (((0xd580dd26e5fcbab8 * radix256 +
           0xdba70d128d81229ffc0a35c30eeb53b3543ce0465aa255b3ccb84cdd118fd898) * radix256 +
         0xa7c4c2820260e2576870f25c9a301b6500b4c6566a103e7fc786ccc2985b9b01) : ℤ),
    q :=
      -(((0x7ce4373cf3380ae8 * radix256 +
            0x99df01f32a94aafb28100ac630269d33edf80c61d3b36b90cc8116181db53721) * radix256 +
          0x7ae60c9523bce06c23447733aeb92007504669e97f3dcd2f7cd23fc368cf40a7) : ℤ),
    nUb := (0x117ec9852717b225882fc87028f100000000 : ℤ) },
  { k := 497, b := 725, Q := 743, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x3e694e7fb9ae48574 * radix256 +
            0xb2442551ed742d3234c28a32b9270ddd625dd5ba18f807c9b7acf3eca34dfd63) * radix256 +
          0x4a2d006981aeca276b8127884519e619995abf9b9173632f90d6406d2432c809) : ℤ),
    w1 :=
      -(((0x62eb6e8fc55cfb83b * radix256 +
            0x3246a0d2b3fe5948425a29df74a23353c7e42349b219b64ffbf6f4cc10985015) * radix256 +
          0x92409e0fc38f818d805e94b6dbd41bf80f8275e7afb960ed6e98f27ab8a4b2b) : ℤ),
    w2 :=
      -(((0x90ea283b9f5577e59 * radix256 +
            0x6e3a18382ddf4cb58068f0bc066f4d4785cec78beaf9da8a958f85284486086b) * radix256 +
          0x1747ec8b5f17a524385c141ffead6be5e3232a6a6e4fdb905eac5c6c841bd557) : ℤ),
    w3 :=
      -(((0xaf35f86de7a745098 * radix256 +
            0x7045745648e9120134b34c49f9c76da324b1e5044ac1e4f9d1a81d502225dd8b) * radix256 +
          0x627a2551e9804e77c83b95b293d687e3b09434437380be9326b6e8cfe2d983c) : ℤ),
    w4 :=
      -(((0x3e694e7fb9ae48574 * radix256 +
            0xb2442551ed742d3234c28a32b9270ddd625dd5ba18f807c9b7acf3eca34dfd63) * radix256 +
          0x4a2d006981aeca276b8127884519e619995abf9b9171fb060aa3faf31179b22e) : ℤ),
    q :=
      (((0x248220100baeb32c6 * radix256 +
           0x80027b80c68a2c160d979facbb7b257665864d8f9921ae86444a00df6d4a52b1) * radix256 +
         0xbef709777a8a2df16c84c1c328a35ba5e79d67c2ec40231be9e18e9c0a5068f9) : ℤ),
    nUb := (0x11be6125571bb4ac755e74c41e5b5b39c9f0 : ℤ) },
  { k := 498, b := 725, Q := 743, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x3e83127d9d8324a19 * radix256 +
            0xd46d2a49bc70ebd0845203edeb6a24384075f71a941224201faabc1ca9538c75) * radix256 +
          0xc0ae22c6f85e6be92a1fb05770c6b366767c88b8943c33c590fd3e72958cf05e) : ℤ),
    w1 :=
      -(((0x631444f610f561174 * radix256 +
            0x2a12c89a4ffb9b01b72747cc70f93ac93d4844ae2bbdcbe17d9f560a403a24f0) * radix256 +
          0xe3d5df9bd23449d60a5b3da97a2250fc7e50cb7005251a7cfe181a3cd095fa6c) : ℤ),
    w2 :=
      -(((0x9125fba6c71e39198 * radix256 +
            0x403630e86f319db4e29d54f855739d5204ed6aff67c9dccf38b7e87869b17660) * radix256 +
          0x4229ffe3bd468ca59a93187ed7b37bd46ac04b74ed0a0e1f2a114d99a28754db) : ℤ),
    w3 :=
      -(((0xaf7e4db8204b824c7 * radix256 +
            0x6396e803945669a7c25c05ac3980d10727eb5f1a8ffcfc4d779d7b698afcb07f) * radix256 +
          0x944a156db568c18d7d6aec202e5413b45b43184598492473e9e0345da5a8524e) : ℤ),
    w4 :=
      -(((0x3e83127d9d8324a19 * radix256 +
            0xd46d2a49bc70ebd0845203edeb6a24384075f71a941224201faabc1ca9538c75) * radix256 +
          0xc0ae22c6f85e6be92a1fb05770c6b366767c88b8943b7f6675e1c0f7b5631324) : ℤ),
    q :=
      (((0x2491327873723c75a * radix256 +
           0x55a59e50938aaf3132d543de858f1690fcd24d9397aba7c15df499ed96e6987b) * radix256 +
         0x2327bcd4d9d5ddece03b8d52095b9d9607d442b7724622dc3eaa255e416d0b5b) : ℤ),
    nUb := (0x11febe7f45a407fcbf8e889eb8a8377d3800 : ℤ) },
  { k := 499, b := 725, Q := 743, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x284b7ee99181e812d * radix256 +
            0x1127c42de3e85c367c7eef0f6fd418b8f2e385f6d33ac8f2f69f86a9c2977b15) * radix256 +
          0x12c9b3a196d5922de2927d345bd78313c95a1786b6fa6f98f25187e797a0219d) : ℤ),
    w1 :=
      -(((0x3fddac877db66a407 * radix256 +
            0x3498f360f269781345fb9dac5c7bbb0ff15ea95017c64cd1168805757fe5297c) * radix256 +
          0xc0807ed596903a9eac2b3b86c895fbec8176dda2da98bec6bf63d4dbdc6341bb) : ℤ),
    w2 :=
      -(((0x5d8fd6e2ca145dac9 * radix256 +
            0xc17abc7af865142def16ef4a890c42d5ff687e23ad9bc5618a05a8bc541acbd9) * radix256 +
          0xa93989ae494d31de302437514546d6cd92dc6df6413da1b0a7c84453126a1510) : ℤ),
    w3 :=
      -(((0x711f41fd4db6e4730 * radix256 +
            0xa4892295a18e76728e3ab189fffdc93c56f1104feb1bc93cddceef36bafad784) * radix256 +
          0xd2419c3412981eb60634cb03d4b5b11e3f5e8a06f9937e61298dea0d58a3471c) : ℤ),
    w4 :=
      -(((0x284b7ee99181e812d * radix256 +
            0x1127c42de3e85c367c7eef0f6fd418b8f2e385f6d33ac8f2f69f86a9c2977b15) * radix256 +
          0x12c9b3a196d5922de2927d345bd78313c95a1786b6fa3576d4fd66db7d0908b6) : ℤ),
    q :=
      (((0x17922d9dec34822da * radix256 +
           0x23712f330e811bdcc97cae9ceca7a256fe7b2359448b83de1fe87ecbbd4dae67) * radix256 +
         0xadb6cb33ffbaa870c998be526cbe78d8b81cc61c240f180808f5151a85e81af3) : ℤ),
    nUb := (0x123fe3923b99eb460b6f15b59bdb39c32750 : ℤ) },
  { k := 500, b := 725, Q := 743, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x4d77e43c10171753 * radix256 +
           0x46f228d97c59d475a866445a4d733feb3a9162935eea0d767cc4caf9a41be79e) * radix256 +
         0xda83f1ce8942dfb3a9b452ffde900bf694b0369373930eae5eb609fd85a5f7d) : ℤ),
    w1 :=
      (((0x7ac8cdedeb95fc44 * radix256 +
           0x6071c4363a130a4163a8760ebcf38e860c673cf5ed1dda4ebd7a7ad06ba0951c) * radix256 +
         0xd78d313faf69b37cbcb5f93066660d74443960ec45a5bc6253490e8545daa59e) : ℤ),
    w2 :=
      (((0xb3e039e4a2718ff1 * radix256 +
           0xd8a439285f4ad722340d7322f07c1788e6185dd5547f4d771309c5934bb29df5) * radix256 +
         0x2cf1f751359d914eb4fe3aa4a6cbaa6d2e570a0b8bdf4a9c2fc733836282c7d3) : ℤ),
    w3 :=
      (((0xd97b28887dfb4365 * radix256 +
           0x7ad24cb274ba66cbd38c79bd26b06567a4abb44a789269484532c800412f098a) * radix256 +
         0x46f2563a790d449a085e9bc01f7414965ef13d1b3b2fb61f9d40533d7b938a) : ℤ),
    w4 :=
      (((0x4d77e43c10171753 * radix256 +
           0x46f228d97c59d475a866445a4d733feb3a9162935eea0d767cc4caf9a41be79e) * radix256 +
         0xda83f1ce8942dfb3a9b452ffde900bf694b036937392d6ccaf2628de83946c1) : ℤ),
    q :=
      -(((0x2d50e9b1db7ee4f1 * radix256 +
            0x197f9b5cbdb935cbbb4231b46f804e9ad1d5da628e33ccd840b5afd6c784ad7e) * radix256 +
          0xc9e4f222c6d58581821ab400687d0cb4daee5d830e73559ddcbe42c4932cb0f0) : ℤ),
    nUb := (0x1281d261a172b23ea62478e1b4610bec0000 : ℤ) },
  { k := 501, b := 725, Q := 743, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x4d77e43c10171753 * radix256 +
           0x46f228d97c59d475a866445a4d733feb3a9162935eea0d767cc4caf9a41be79e) * radix256 +
         0xda83f1ce8942dfb3a9b452ffde900bf694b0369373930eae5eb609fd85a5f7d) : ℤ),
    w1 :=
      (((0x7ac8cdedeb95fc44 * radix256 +
           0x6071c4363a130a4163a8760ebcf38e860c673cf5ed1dda4ebd7a7ad06ba0951c) * radix256 +
         0xd78d313faf69b37cbcb5f93066660d74443960ec45a5bc6253490e8545daa59e) : ℤ),
    w2 :=
      (((0xb3e039e4a2718ff1 * radix256 +
           0xd8a439285f4ad722340d7322f07c1788e6185dd5547f4d771309c5934bb29df5) * radix256 +
         0x2cf1f751359d914eb4fe3aa4a6cbaa6d2e570a0b8bdf4a9c2fc733836282c7d3) : ℤ),
    w3 :=
      (((0xd97b28887dfb4365 * radix256 +
           0x7ad24cb274ba66cbd38c79bd26b06567a4abb44a789269484532c800412f098a) * radix256 +
         0x46f2563a790d449a085e9bc01f7414965ef13d1b3b2fb61f9d40533d7b938a) : ℤ),
    w4 :=
      (((0x4d77e43c10171753 * radix256 +
           0x46f228d97c59d475a866445a4d733feb3a9162935eea0d767cc4caf9a41be79e) * radix256 +
         0xda83f1ce8942dfb3a9b452ffde900bf694b036937392f2bd86ee196e049d31f) : ℤ),
    q :=
      -(((0x2d50e9b1db7ee4f1 * radix256 +
            0x197f9b5cbdb935cbbb4231b46f804e9ad1d5da628e33ccd840b5afd6c784ad7e) * radix256 +
          0xc9e4f222c6d58581821ab400687d0cb4daee5d830e6ff249b28a775df86707e6) : ℤ),
    nUb := (0x12c48cf5058ede50b6050c52f8a3b692b330 : ℤ) },
  { k := 502, b := 725, Q := 743, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x4d77e43c10171753 * radix256 +
            0x46f228d97c59d475a866445a4d733feb3a9162935eea0d767cc4caf9a41be79e) * radix256 +
          0xda83f1ce8942dfb3a9b452ffde900bf694b0369373930eae5eb609fd85a5f7d) : ℤ),
    w1 :=
      -(((0x7ac8cdedeb95fc44 * radix256 +
            0x6071c4363a130a4163a8760ebcf38e860c673cf5ed1dda4ebd7a7ad06ba0951c) * radix256 +
          0xd78d313faf69b37cbcb5f93066660d74443960ec45a5bc6253490e8545daa59e) : ℤ),
    w2 :=
      -(((0xb3e039e4a2718ff1 * radix256 +
            0xd8a439285f4ad722340d7322f07c1788e6185dd5547f4d771309c5934bb29df5) * radix256 +
          0x2cf1f751359d914eb4fe3aa4a6cbaa6d2e570a0b8bdf4a9c2fc733836282c7d3) : ℤ),
    w3 :=
      -(((0xd97b28887dfb4365 * radix256 +
            0x7ad24cb274ba66cbd38c79bd26b06567a4abb44a789269484532c800412f098a) * radix256 +
          0x46f2563a790d449a085e9bc01f7414965ef13d1b3b2fb61f9d40533d7b938a) : ℤ),
    w4 :=
      -(((0x4d77e43c10171753 * radix256 +
            0x46f228d97c59d475a866445a4d733feb3a9162935eea0d767cc4caf9a41be79e) * radix256 +
          0xda83f1ce8942dfb3a9b452ffde900bf694b03693739300b5f2d211b5c52194e) : ℤ),
    q :=
      (((0x2d50e9b1db7ee4f1 * radix256 +
           0x197f9b5cbdb935cbbb4231b46f804e9ad1d5da628e33ccd840b5afd6c784ad7e) * radix256 +
         0xc9e4f222c6d58581821ab400687d0cb4daee5d830e6e3fc016b252262efbed33) : ℤ),
    nUb := (0x13081558229fc4ba1c99a3069ce73c2de800 : ℤ) },
  { k := 503, b := 725, Q := 743, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x5294e191dc09cae0d * radix256 +
            0xc1c4ee7f5d094f1f3b2a1f03e752658abd0b87aac0307a09340bcec0d2fe6adf) * radix256 +
          0xbbf833ae57073088a2a02135984cd991f408cee9a4d10f9bc3903c636b1751ea) : ℤ),
    w1 :=
      -(((0x82e380fac1ccbc7f7 * radix256 +
            0x55f0e697a9a0007f0d15df82553bbf04d4d7e80fbd2a5e1b795d206859984115) * radix256 +
          0x936d93235e8ce775a9b452dcdf9de60e5b32b215e6e1cfc2e080acf121d906db) : ℤ),
    w2 :=
      -(((0xbfbf9b1909e25ce7e * radix256 +
            0x3f6f22525673d27feeeab895f81da0dc77c5e4964785f6a8c489ed9d0d1c02f6) * radix256 +
          0x9a3c71bd2ab4df7e7ed0b2ac3a1b5cb6358830a7920b4bffbc2b80f08144d174) : ℤ),
    w3 :=
      -(((0xe7d5f4ea7037b01c5 * radix256 +
            0xf01fff3997f8fbab0a126fa387ea85b4144257498c326dd27bcd3a3bebdf05c0) * radix256 +
          0xe3dd7adda6bcdceb975d4df6106a440d52b33c00dc99453e30dbcb6a97ab64b8) : ℤ),
    w4 :=
      -(((0x5294e191dc09cae0d * radix256 +
            0xc1c4ee7f5d094f1f3b2a1f03e752658abd0b87aac0307a09340bcec0d2fe6adf) * radix256 +
          0xbbf833ae57073088a2a02135984cd991f408cee9a4d10829860db351c7079cb3) : ℤ),
    q :=
      (((0x304e9f68e5c2f19e9 * radix256 +
           0x942bf8184c96b15fd1ebc07e6de9597a17cc6064fcf9e412455151a78699d635) * radix256 +
         0xd7755f750785b6ed071431a747510c7c6729e32c421f503e139082633d7a1d2c) : ℤ),
    nUb := (0x134c6d9ae613c4fb5b4b9f378554f3d52c90 : ℤ) },
  { k := 504, b := 725, Q := 743, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x10f4a682e83c5cf15 * radix256 +
           0x94952b0c8fc3b9025d3bdbb35b89966f70606171d2254f98ea85c3cd66139786) * radix256 +
         0xa48ce199c4be886e365185d52827db8b391e7ff9326be31e8299455421b99c8b) : ℤ),
    w1 :=
      (((0x1adfc4a6aba61fcc7 * radix256 +
           0xfa294c1438c12e97a72e52aaba1447a26a8b6adaea9608eef36f2ea02bd2eeea) * radix256 +
         0xb1b85d80ffd9b44d86fabf09d0d1ec7a445ed580167b0784fc8bbf9dfd13b480) : ℤ),
    w2 :=
      (((0x275ead9e3149ee6b8 * radix256 +
           0xcb6fd1b3b298714224803e9f4545a6e8e3bd9283da2c00e8a53daf20a2436d8d) * radix256 +
         0x7e8f601df8c9989bab958765a1afe1e3561ad250096b950e231afd633a2ed546) : ℤ),
    w3 :=
      (((0x2f99bf11af1a5fc8a * radix256 +
           0x54f29bba7f515c2f6ed1d21873ded7b3557dc3d8668cfe34282f5b7244153de8) * radix256 +
         0xa99a0c70fc08eb263f4215cda1584be42e11a033049914999df00a5897ba4f59) : ℤ),
    w4 :=
      (((0x10f4a682e83c5cf15 * radix256 +
           0x94952b0c8fc3b9025d3bdbb35b89966f70606171d2254f98ea85c3cd66139786) * radix256 +
         0xa48ce199c4be886e365185d52827db8b391e7ff9326be25ad0b848bc02875b08) : ℤ),
    q :=
      -(((0x9eb1e23c369c2db2 * radix256 +
            0x65942107a8fd759549f276f75e8ab132fa2b09691870b95608e96ad2c5bf5764) * radix256 +
          0xd2b7be73b1b2bdf50a93934a8aa10ef0b405586e410a3e40dd6cdb9a82b23ab) : ℤ),
    nUb := (0x139197d1768912f1cc2a7580c21c22000000 : ℤ) },
  { k := 505, b := 725, Q := 743, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x4b28fafe1f7b1d144 * radix256 +
           0x41672c864719d17951f4b2bcd05a77620bf300b0b79e82525b098bd3a48c914) * radix256 +
         0x2c8e88c07de68204fd8cc86d2fe3d878baa986c4aacb51ac9c4d2240183f1639) : ℤ),
    w1 :=
      (((0x77203b8375f33d48c * radix256 +
           0xf4dfb19d85c34c94deb618bdce8f0fd90ca6e1329b522f3bbb2be48179eea138) * radix256 +
         0xd19ae438f9fcde2452cc101fdafe95c9ccc93135a303ecd0059b65e2bd9c9834) : ℤ),
    w2 :=
      (((0xae842c4d77caaccb6 * radix256 +
           0x5effd948755d4b73411d28a48000d8da126275e442b34a9b8d2faa5fac775492) * radix256 +
         0xb2e435615a4b9c6fe01b50b8b92e78c6da8de1108811ccb736ff1eaa197d64aa) : ℤ),
    w3 :=
      (((0xd30042da512950542 * radix256 +
           0xe7c94e7149648cf80562227497964806b334145cac07a94da87ee5235b8f7fd9) * radix256 +
         0x75d75b6d590dd60d91bbb43d724b489e475638be225a22ef8acc444e5f12188a) : ℤ),
    w4 :=
      (((0x4b28fafe1f7b1d144 * radix256 +
           0x41672c864719d17951f4b2bcd05a77620bf300b0b79e82525b098bd3a48c914) * radix256 +
         0x2c8e88c07de68204fd8cc86d2fe3d878baa986c4aacb4ffae0d542f178edb8a6) : ℤ),
    q :=
      -(((0x2bf74085567820348 * radix256 +
            0xf0c93ed52151af7d4996cd9201896862ebe7b1278fd84716957b4bc43fa5d824) * radix256 +
          0xa50c5b787c165c1f553f47b2ab1abd51121faa70f83beeca2e036758ce7693f4) : ℤ),
    nUb := (0x13d796143a4717f980326e69e18e4d948a70 : ℤ) },
  { k := 506, b := 725, Q := 743, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x538bd41afc10a8752 * radix256 +
            0xd95dcfb8a3a0175d7a6efdeebf09deaf313a6726d82bf7c341a7ecd4ffa389f0) * radix256 +
          0xeb4e95e5120435fbc128c546b5f958edd14b6345930564fb19ea0848eb59d771) : ℤ),
    w1 :=
      -(((0x846ae7fce4e07ab82 * radix256 +
            0x272b3f52f2ff004ee28cf653018d10390a7987bb25a44896841cbdccbcea3063) * radix256 +
          0x666d8954142f4602088663ddc2b1cfd804739d089700787110ea0733d4a464fe) : ℤ),
    w2 :=
      -(((0xc1fcfffde9240db85 * radix256 +
            0x159edf69324d2d8326f5560237358f6016b1d1baadc48e3a97096a2ee249941c) * radix256 +
          0x6b332ecce946fed2220a5665004ce91cbdf8c21156e5aadf8ef319ae48323044) : ℤ),
    w3 :=
      -(((0xea8b39c8719142a01 * radix256 +
            0x13b7444186750350f0fe14d3df42956640529370706fb2b55429ed853cb64a10) * radix256 +
          0xc5cb856b1e486af64547872d57de0198d17a4ecad3c6df81452bac904cfb6688) : ℤ),
    w4 :=
      -(((0x538bd41afc10a8752 * radix256 +
            0xd95dcfb8a3a0175d7a6efdeebf09deaf313a6726d82bf7c341a7ecd4ffa389f0) * radix256 +
          0xeb4e95e5120435fbc128c546b5f958edd14b63459305640a09af946738e635cc) : ℤ),
    q :=
      (((0x30df13e1e8cfd242f * radix256 +
           0x4dcd6f9a4f5ee8f1681df86442833189d93f20944d7850d34274d0f7bd46a672) * radix256 +
         0x7b1ef36f022b1006475d9e970cb876ea332839c303fcedbd8f55fca1ac1f9483) : ℤ),
    nUb := (0x141e6a7fddbe6e73147e7814e41dcf9bd800 : ℤ) },
  { k := 507, b := 725, Q := 743, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x3c22ab15e01550b59 * radix256 +
           0x9ef2037f4292a547fc993fd69e46ae15fc5fca0169017525df81f0c0760648b) * radix256 +
         0x5b7ada6d0b2f261f58e60f6d375dbcc273a5365e780fd44eb3eea8d402365701) : ℤ),
    w1 :=
      (((0x5f4ff8d3102a7be21 * radix256 +
           0x3409d8f1b3569741a0820f84babf5a865067568d3d81ad3c6f7168ccf801ef86) * radix256 +
         0x7d0425b08cf9001d842acb5135d97bb2aa3650a6bf199549c30a20f12493ed84) : ℤ),
    w2 :=
      (((0x8ba150167cf6ecf49 * radix256 +
           0x1e06615e43bda401553baa5fad7a2624c9ff4452f9e3fca17e25933d6e5c7943) * radix256 +
         0x9df09fb28e2dd5768a3638d36e635e237474bac0d84b10cd657c1a08996ad255) : ℤ),
    w3 :=
      (((0xa8d24c3ec191e10cf * radix256 +
           0xbb7fc5024dbb0d1069f5a3406a8109e13bfc6a6616b4a1c19f0dd2fa15ff19df) * radix256 +
         0xe1af9ebf185f21b07dd06468e19c6c7d3cf5c459fa402f8130e0f48c7bee954a) : ℤ),
    w4 :=
      (((0x3c22ab15e01550b59 * radix256 +
           0x9ef2037f4292a547fc993fd69e46ae15fc5fca0169017525df81f0c0760648b) * radix256 +
         0x5b7ada6d0b2f261f58e60f6d375dbcc273a5365e780fd3f7f21ee2bf9ae96b8a) : ℤ),
    q :=
      -(((0x232d4dbd30152b2c8 * radix256 +
            0x2a1ab8b9bf2d6ced20b87b8750daefa4f0a159ed26f195ea117949c0f0a18afb) * radix256 +
          0x21894b4381c9d9fe2b44bbe3fe7bbef036911a48470a6c0276b3f4561c007070) : ℤ),
    nUb := (0x146617355a0f7b09cfced9c59e251bf16bd0 : ℤ) },
  { k := 508, b := 725, Q := 743, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x80000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x8ae6ca51fe2941b0f * radix256 +
            0x994417fe10f657e325489ebe6c093d6dbea3bf961b36a2293ac8d6b4567d7a3e) * radix256 +
          0x5b16f2aebd496a14e4a90673811077a93e7b61b7c3ef1b46e6770f2d67632564) : ℤ),
    w1 :=
      -(((0xdc2759665b29f2d1d * radix256 +
            0xd0a6492b6b36a653faefe5ebbb0410acafdc05aed5e7c13a29e5cbdc318bbdd6) * radix256 +
          0xd625f707d8c6dc78159c068f5f2a3213f3cbefcc2125bff0e3bc535e4036d895) : ℤ),
    w2 :=
      -(((0x14284f449b000d6e80 * radix256 +
            0xa39febaaf029d2dbd91f8cbb2121515ba4ba598f8f5cb75399a658499bef1625) * radix256 +
          0xb905c0fdc1c7ee00e180befccd9117d8b6d8b9e46b4b213a4f6c18a19ad25995) : ℤ),
    w3 :=
      -(((0x185f2251f54db95044 * radix256 +
            0xb7a25ec74701794a22145067422eb06fa4dfaaae4a510a03318cd1eddd0d806d) * radix256 +
          0x515b39c4e9aaadf7b2af8d3e253787d2688db90836397c8f541589f8aeddb272) : ℤ),
    w4 :=
      -(((0x8ae6ca51fe2941b0f * radix256 +
            0x994417fe10f657e325489ebe6c093d6dbea3bf961b36a2293ac8d6b4567d7a3e) * radix256 +
          0x5b16f2aebd496a14e4a90673811077a93e7b61b7c3ef1ae2b4384842b7b9c37a) : ℤ),
    q :=
      (((0x51408f145d00b120e * radix256 +
           0x3762312d5a404e70d5a7472d4efad33ef1384618bab11f10ef1cf527db0e4398) * radix256 +
         0x7b0f04591b7d726330f3001bde19ba6ab5508e145d376a93e74583172866c5bc) : ℤ),
    nUb := (0x14ae9e59fb97a71659ce9afa535d41440000 : ℤ) }
]

private lemma certs_479_508_ok :
    checkFiveDBatch 479 508 certs_479_508 = true := by
  decide +kernel

/-- For $479 \le k \le 508$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_479_to_508_le_620 {k n : ℕ} (hk_lo : 479 ≤ k) (hk_hi : k ≤ 508)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 479 508 certs_479_508
    certs_479_508_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
