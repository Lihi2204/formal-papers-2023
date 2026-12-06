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
# Certified 5D LLL Bounds ($n \le 620$) for $149 \le k \le 178$

Verifies 5-dimensional inhomogeneous LLL certificates for $149 \le k \le 178$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_149_178 : List FiveDCert := [
  { k := 149, b := 660, Q := 678, N := 4,
    uLo :=
      (0x20000 * radix256 +
          0x4a8000000000000000000000000000000) * radix256 +
        0x104c0000000000000000000000000000000043a3b87ffffffffffffffffffe,
    uHi :=
      (0x20000 * radix256 +
          0x4a8000000000000000000000000000000) * radix256 +
        0x104c0000000000000000000000000000000043a3b880000000000000000003,
    w0 :=
      -(((0x2e01 * radix256 +
            0x42e6ca7fe938ff00e30a3cc3dd398810c85d5b51cbd67caaca300b699875139a) * radix256 +
          0x3200dbea7ea555839c51819069051fd7976840e6c6f729ab585399711818e97f) : ℤ),
    w1 :=
      -(((0x48ea * radix256 +
            0x847fd7c95bdfb9a219456b93978ec1101d90bd650269266b70cf52077929c6c9) * radix256 +
          0x3174de88df1c844b300e5253a6bb013575afe73bd3ee7f7ff2d45c1ff5c51582) : ℤ),
    w2 :=
      -(((0x6ad1 * radix256 +
            0xf43789fa07ff1de32c637b56dfeeb61d181dfc9826ac89770e81d27bb823c865) * radix256 +
          0x3ddbd727c2eb45659e3f2daa6ac99557f21fea44cb44fa99a234c0d7e307a85d) : ℤ),
    w3 :=
      -(((0x8126 * radix256 +
            0xf3dbee28cbc0030ba1f12e2e4011582e46909d065435e7ce88a1350b328088db) * radix256 +
          0x8b1e5e8cf6f614a48495c8964fbef2fa55b08eef2da32badcf2367289a27c246) : ℤ),
    w4 :=
      -(((0x2e01 * radix256 +
            0x42e6ca7fe938ff00e30a3cc3dd398810c753df555b96ac1dd531f98572b475e3) * radix256 +
          0x1073df2451af0f8c24b10c6dec70ee1d1bad81081ec09c32aceae7527569faf2) : ℤ),
    q :=
      (((0x1ae9 * radix256 +
           0x41990d4972a6baa1363b2ecfba5538ffed4d155e30777a82582edbfe2c64641a) * radix256 +
         0x383ade8c736faea26b76fab61477252fdf0fcf89df47a1120a1378f4bac4f96d) : ℤ),
    nUb := (0x84516a6f51927188b31c5e28502d409e : ℤ) },
  { k := 150, b := 660, Q := 678, N := 4,
    uLo :=
      (0x10000 * radix256 +
          0x12c000000000000000000000000000000) * radix256 +
        0x21084000000000000000000000000000000045021cffffffffffffffffffe,
    uHi :=
      (0x10000 * radix256 +
          0x12c000000000000000000000000000000) * radix256 +
        0x21084000000000000000000000000000000045021d0000000000000000003,
    w0 :=
      (((0x5c41 * radix256 +
           0x741fa75f85e99ba8677dc8722ab177726b4cd545fbc94f32f86979e80298e606) * radix256 +
         0x4f29d59978df2fc4482f8e3b9b006ff4eab502d26cf5189d4631903bfb722dfd) : ℤ),
    w1 :=
      (((0x9238 * radix256 +
           0xc740b6a734fd2075fdd0ad59e4a8bc7b3eda73e570d0181c965fa16e07802b53) * radix256 +
         0x859ea808a3f9fedcbf534487cd49a7b9ca3ccc10a7d1522762a70f9792c81bae) : ℤ),
    w2 :=
      (((0xd636 * radix256 +
           0x7709d506e5fc236aa66cde5bb2e5df80cc48ed1aa580b64b2b7f27b4210140b) * radix256 +
         0xbd0aad80b30b13885a4e7d19ff867d17b50dd3e8caca95176bf271e855bb3c82) : ℤ),
    w3 :=
      (((0x102fe * radix256 +
           0x931b23fc49c6abd89d1a6560686f9491addec9c245bd97047a8d2df21dcd6569) * radix256 +
         0x60ec31a7ed75cc260fd86ab4059f28dcda48a5c368a4b18085d1b580a5b4b25e) : ℤ),
    w4 :=
      (((0x5c41 * radix256 +
           0x741fa75f85e99ba8677dc8722ab177726a42a3b4fc5e4bd0327b7550e8cd7492) * radix256 +
         0xdd2879e6a40abe368401db2a97492d7512af4a4c649bdcf9f4ad3a6320e189e8) : ℤ),
    q :=
      -(((0x35f7 * radix256 +
            0x53210f47af1384cd9652e4e7b9f745096d198b42c9c1123874417803e5ebb639) * radix256 +
          0xf93dbde949bfd345c4254796bdf7c97e0b7f70449275896b3faf4a1ca0615407) : ℤ),
    nUb := (0x8aa92fa2e0c9c02f2d0d21c2e55ddd20 : ℤ) },
  { k := 151, b := 660, Q := 678, N := 4,
    uLo :=
      (0x8000 * radix256 +
          0x4b800000000000000000000000000000) * radix256 +
        0x42f2800000000000000000000000000000004665337ffffffffffffffffe,
    uHi :=
      (0x8000 * radix256 +
          0x4b800000000000000000000000000000) * radix256 +
        0x42f280000000000000000000000000000000466533800000000000000003,
    w0 :=
      (((0x6c75 * radix256 +
           0x3c9a5b634bd02dad2c48b0cb6adb7990f95c2dd5e350994f0492257b0ae5e5f8) * radix256 +
         0xe51584dd827be06789982ae49829f16dffbc84a24de68f96976d7893a928172d) : ℤ),
    w1 :=
      (((0xabe6 * radix256 +
           0xdbea1f4ca2f1176affe32617a024a41108152bc0af160d5942507a09ba7b14a0) * radix256 +
         0x7dcba9fdc27d27b24cce7a585a57fef864735d561e1c562c8031d8a630bb0f66) : ℤ),
    w2 :=
      (((0xfbd4 * radix256 +
           0xe21b0d5c299cd2dfbd908d103d7475c83c1a57aee5ac00e8b7949c5a9e514527) * radix256 +
         0x6e9fd6b9abdea90a450a567d9a81478480ab527f1d2527f1527f55168adb89be) : ℤ),
    w3 :=
      (((0x1307a * radix256 +
           0xdfbe42d80a128dbb6d3d5978159ebd9713c878d8870533923ca04365fbd12434) * radix256 +
         0x55814f118b9372783adf222e208831d1ec51a491de184176692ff97b868df15d) : ℤ),
    w4 :=
      (((0x6c75 * radix256 +
           0x3c9a5b634bd02dad2c48b0cb6adb7990f8bfb510efdab415fcd97aa2f1eb97c8) * radix256 +
         0xebf8461563e61ac7356a6a8da497c76cad63e91bf2f9941cb4918134c6c84a02) : ℤ),
    q :=
      -(((0x3f71 * radix256 +
            0x9f4fc3e95720e9bdd39a754c35492a806997204ad8e73c7e0efc360d30f1412e) * radix256 +
          0x43b20b67999a0ce4e46cd8999dfaa9e5133c9731ecd4f1738cbc4cc4d17f2d52) : ℤ),
    nUb := (0x9143390422f0155d83fa6cdde26c2ae6 : ℤ) },
  { k := 152, b := 660, Q := 678, N := 4,
    uLo :=
      (0x4000 * radix256 +
          0x13000000000000000000000000000000) * radix256 +
        0x87ac0000000000000000000000000000000047cd03ffffffffffffffffe,
    uHi :=
      (0x4000 * radix256 +
          0x13000000000000000000000000000000) * radix256 +
        0x87ac0000000000000000000000000000000047cd0400000000000000003,
    w0 :=
      -(((0x1ba * radix256 +
            0x29b81b9d767a345ff8066fab6399528b18352dd7a99c97c1c43ab8f5bebfc2fe) * radix256 +
          0xc45680f47ea2fddce1e1fe14869cab62afe4589cd99a4d6ef97d975129537ad1) : ℤ),
    w1 :=
      -(((0x2bc * radix256 +
            0xcfccda27c8c4f749cbc9ac4128fd1da0f9eb971e3e9d21e334f49b2cce2def3e) * radix256 +
          0xa60a1a8989a53341e12e40f0a3bedca3933df7194202abcfffde457fa79d5a1a) : ℤ),
    w2 :=
      -(((0x402 * radix256 +
            0xabad3cc9b852e2bc09600a57be4f6e77da8b8773caebb1d4f30478d28f405995) * radix256 +
          0xc0b787083c0cdbbdec858314a9220944d46d3ead717e7df12968952785e7ed10) : ℤ),
    w3 :=
      -(((0x4d9 * radix256 +
            0x4ef1d55a638ea0c7a164d998100a3b524c107ae3be095e849990afeb5d909a18) * radix256 +
          0x9280f96fd3ad19690272b283e6fd3bb8b2e4176b629cc15845306860e2687fbc) : ℤ),
    w4 :=
      -(((0x1ba * radix256 +
            0x29b81b9d767a345ff8066fab6399528b1833eee3a7656f10da4c8dd526ccda97) * radix256 +
          0xe5b10abcee07376c6732ec51e0523c829e8ef808371c55f8f504a916653d0889) : ℤ),
    q :=
      (((0x102 * radix256 +
           0xa614be8a524ac2e9d3c33c95c563cb15e270e1ee8b3ffee4def7c39a8fc6b5b9) * radix256 +
         0x61c50c2d8bb5f904f812e0c44b3b1c58625437783f96e2fa4d3b83769c22f0ab) : ℤ),
    nUb := (0x9821c39ec0427d5c086e48d8e6880000 : ℤ) },
  { k := 153, b := 660, Q := 678, N := 4,
    uLo :=
      (0x2000 * radix256 +
          0x4c80000000000000000000000000000) * radix256 +
        0x112ec000000000000000000000000000000004939967ffffffffffffffe,
    uHi :=
      (0x2000 * radix256 +
          0x4c80000000000000000000000000000) * radix256 +
        0x112ec000000000000000000000000000000004939968000000000000003,
    w0 :=
      (((0xc6f * radix256 +
           0x41bd46063218575ee4f29d60b62b49218022aa277b27637888c9f803c24b091d) * radix256 +
         0x3545489824d88832854f0e216c5ed0d9abeffafe710362856e623939c796285f) : ℤ),
    w1 :=
      (((0x13b5 * radix256 +
           0x57b7db6aaf33415d9b308ec7d4038cdc4abdb3be4e156ca4d3f3b573edaff992) * radix256 +
         0x179b808f35866f1ab65db206044ae107e3a4acc6bd0e9eeccab0fe5eb121f781) : ℤ),
    w2 :=
      (((0x1cdf * radix256 +
           0x4b1b36dc785dcf77e117f10d3e44a34311f58521027d1962eb57b9ff7a19c91d) * radix256 +
         0x817871f3584e14bb90185126cc592caf2f7ed565bfedde9d279390652fc87f98) : ℤ),
    w3 :=
      (((0x22e8 * radix256 +
           0x8818e323398cf9273235812af5eff8c1e0a6a6b7bb77ea4448811eb984e4aec2) * radix256 +
         0xda2384cf618b91271666608997eca56162d8536fb54d7c4f236e85ac8f07107b) : ℤ),
    w4 :=
      (((0xc6f * radix256 +
           0x41bd46063218575ee4f29d60b62b4921801e2e097a7b285897698e814db925bc) * radix256 +
         0xa99c37ea4b70c45cffdf10ceb5be8850551a6e362fbd42cf22af8862b4ff35c5) : ℤ),
    q :=
      -(((0x746 * radix256 +
            0x15fa95647d1ae9feb63df1671dd843bacd3ec0948da0d54e5a9280e21bec17f1) * radix256 +
          0xbf2c09269bffdade3d1eea20c87315375a7420074f11cf09a3648e7487b6ff3c) : ℤ),
    nUb := (0xa7a8bd007639dd03d7050f33231f36e1 : ℤ) },
  { k := 154, b := 660, Q := 678, N := 4,
    uLo :=
      (0x1000 * radix256 +
          0x1340000000000000000000000000000) * radix256 +
        0x22d0c000000000000000000000000000000004aaaf2ffffffffffffffe,
    uHi :=
      (0x1000 * radix256 +
          0x1340000000000000000000000000000) * radix256 +
        0x22d0c000000000000000000000000000000004aaaf3000000000000003,
    w0 :=
      -(((0x31ed * radix256 +
            0x1ffc2cbefe9da54efbbd473e505ab2a50af556b739c9dc1a4f826b046bc7f0f6) * radix256 +
          0x39f6e27a0ba32262f3a5d0da636815825447e145b28e8fdffbf1a3b2c84b1bbb) : ℤ),
    w1 :=
      -(((0x4f21 * radix256 +
            0x9a8f5414c8c7e32c849b9c2b43e93e67b8528c0e1ff24e049269879893801ccc) * radix256 +
          0x9785d9c57bd375f6723bfd0927b03c65cd86aba478fc685aa3f5b915b950059e) : ℤ),
    w2 :=
      -(((0x73ec * radix256 +
            0xda63dc20aeb6afb080d2cc9dba5fcd8bc4c826f2f77db59a6d3c3422878b2a47) * radix256 +
          0x4b1f13446b76ff2e4fe2e85839546962c40b5a75d9df14c548dc432110f30fa2) : ℤ),
    w3 :=
      -(((0x8c29 * radix256 +
            0x276d7b92db12cc95fe80dc7c32db31b2e996d5cfe668232a9fb688395558f58c) * radix256 +
          0xd305ac229205e7855e51784ab40422740eb7e7b345ed8e7e6d82cb9fd7e75dd7) : ℤ),
    w4 :=
      -(((0x31ed * radix256 +
            0x1ffc2cbefe9da54efbbd473e505ab2a50aec55ceba3ca092bd42f39da9c0d452) * radix256 +
          0x4bb1fb9c9b6feeede3761584f4603e214c11a9caadf2ff164f8655fbdd36a3aa) : ℤ),
    q :=
      (((0x1d34 * radix256 +
           0x7a932755ca2a3ddd88de54ecf38e8bc2b2b2bf15222a0be69280d9ca709978f5) * radix256 +
         0x31b668b0b55096bbff06316108d9ce1800883960c6c48d1ea9763d9200214220) : ℤ),
    nUb := (0xaf7b5bb1daba08caa4cd064aa8c50a24 : ℤ) },
  { k := 155, b := 660, Q := 678, N := 4,
    uLo :=
      (0x800 * radix256 +
          0x4d8000000000000000000000000000) * radix256 +
        0x46898000000000000000000000000000000004c21217ffffffffffffe,
    uHi :=
      (0x800 * radix256 +
          0x4d8000000000000000000000000000) * radix256 +
        0x46898000000000000000000000000000000004c212180000000000003,
    w0 :=
      -(((0x7228 * radix256 +
            0x9763d66b3dc3191dfeb74434b2a26f686a6a04ccdddd8b4588b3f5bbf52ccf65) * radix256 +
          0x96816cf22a8266a1cfb0ada2170f778775e67375fed4e4368f4bec1ff8924275) : ℤ),
    w1 :=
      -(((0xb4ef * radix256 +
            0xe1a477cfc8fda2503a257b3ee96143bff9c313aff99346432ff602dec40f018a) * radix256 +
          0x58ea035b534517259d8d314c0d5ccddc58ddb9c070ae47000354f9811e0d791d) : ℤ),
    w2 :=
      -(((0x10911 * radix256 +
            0x6656795bb1e0e3fec71a96dc6c4faab1c4fda2b2aad6fe8a67baf5efe70e0de9) * radix256 +
          0x50a3b85e370ee1f4fcb91f445223fc1e4cb6bbec1a3d99ec8dab1f3a695d9b9b) : ℤ),
    w3 :=
      -(((0x1407b * radix256 +
            0xcce84e107fbdd6ec551184222ce86edeeb3dbc76344f0eada918aa3ad21c9c8d) * radix256 +
          0xd2a7da0b5561093d7e38df2146831ba8806abe24edd8902b256ca949f5db4525) : ℤ),
    w4 :=
      -(((0x7228 * radix256 +
            0x9763d66b3dc3191dfeb74434b2a26f686a5fb9aa191aaf65fb6242e0aeb3f370) * radix256 +
          0x3cd39a3f745b7479f1753e7c9a6e9dfdf6e16f681b7fcc5a1482742b2b69e83) : ℤ),
    q :=
      (((0x42c7 * radix256 +
           0x4a40a1648b3a89323b6e370a36bed457957c8849c7ea2fa3edfab691804ab3ec) * radix256 +
         0xe9df2f2a18307771a2ab2cbeef4b4b2f7ffa9442c4991aeb98c8014be32d653f) : ℤ),
    nUb := (0xb79d8a7d3220908f251c01cbae12db0e : ℤ) },
  { k := 156, b := 660, Q := 678, N := 4,
    uLo :=
      (0x400 * radix256 +
          0x138000000000000000000000000000) * radix256 +
        0x8ee60000000000000000000000000000000004d9c29ffffffffffffe,
    uHi :=
      (0x400 * radix256 +
          0x138000000000000000000000000000) * radix256 +
        0x8ee60000000000000000000000000000000004d9c2a0000000000003,
    w0 :=
      -(((0x2806 * radix256 +
            0x7861515ab01c8269be3ecb62a8a8c4adb4ff5bdda7aea1dd1667d24c14605aff) * radix256 +
          0xa01aa108e0176db1f5062f8c34c18a9cc28a075cdb6270c44a11a59b4f073fd8) : ℤ),
    w1 :=
      -(((0x3f70 * radix256 +
            0x4565f7bc0f33ed6afe0958632ddbd08bffed456e087d29617c6ff5e5c4356ac1) * radix256 +
          0x2cb7e8d34c8651c68156fb696e300ebe208ca4d1fcdb46ee35c87e32dd271dba) : ℤ),
    w2 :=
      -(((0x5cef * radix256 +
            0x912e3fdef74e8f5174768ab9f0a2725a064adea1f6affd088d4450e3bbff975e) * radix256 +
          0xd5c09e789a708bbdcf451b122e23556fbc42f73d2ea81d7ba68e845e8ed65453) : ℤ),
    w3 :=
      -(((0x705d * radix256 +
            0x7a88a9aa7f21788b402d36bcfd1352298c06bb64801197d57f4a375fcf390f3a) * radix256 +
          0xc5436c30f7842aad54bf4d3e3aaa28f4bcec06a08b07926f250fbaf93fe3cc0e) : ℤ),
    w4 :=
      -(((0x2806 * radix256 +
            0x7861515ab01c8269be3ecb62a8a8c4adb4fd8de966911d6d5c7e9033d4d116a2) * radix256 +
          0xc2c5b9a7052c4813f5bc54a26075df2833a126a33930e9afa4c3ceaedbf7de0e) : ℤ),
    q :=
      (((0x1769 * radix256 +
           0xcd04a6615f176b013fca8d0085330bde4c03348376dbb13fa90c257d2c29c37f) * radix256 +
         0xbd3ed634dcbe3a1fc78b7711fd99fa20a546b0c90126d14dc0a34fecc90a28c7) : ℤ),
    nUb := (0xc011e74fddac4320bb78f34aa3ac4600 : ℤ) },
  { k := 157, b := 660, Q := 678, N := 4,
    uLo :=
      (0x200 * radix256 +
          0x4e800000000000000000000000000) * radix256 +
        0x121780000000000000000000000000000000004f1c147ffffffffffe,
    uHi :=
      (0x200 * radix256 +
          0x4e800000000000000000000000000) * radix256 +
        0x121780000000000000000000000000000000004f1c14800000000003,
    w0 :=
      -(((0x4f5 * radix256 +
            0x8a6678097ac1748c9be686042b5787bbc1888ecb8d63c1caa0ac78605ee83633) * radix256 +
          0x6f8724e82c627ad212395f9596733f6df2dacdd6cad07069e68110764a3a7023) : ℤ),
    w1 :=
      -(((0x7dc * radix256 +
            0x2c9df85c25e68bfe26a22589f02632ac1021540b7c02540b34544fe02c6ac385) * radix256 +
          0xa0fea79f892983846ad0e660f5e7546a85612c10ecd2d8ed69675e105b8e0d72) : ℤ),
    w2 :=
      -(((0xb83 * radix256 +
            0xc8343f49b580f29ae4c62d08bc6b36885442d1af3b95aed7dc45e7cb9e054eda) * radix256 +
          0x4f7cf2c73f0d5573e73db874dba24114bc90e4c3b65dc4424f4052789f7605f5) : ℤ),
    w3 :=
      -(((0xdec * radix256 +
            0xd168c26e53b33181bda6d9777637d565887446a858d59f4154f132090f08ec3) * radix256 +
          0x90a86c58b40cbd33d4971514d7259d2b0725731331d62d3778bb74ba2116b2ed) : ℤ),
    w4 :=
      -(((0x4f5 * radix256 +
            0x8a6678097ac1748c9be686042b5787bbc188722d4ffc2f2a882bf6d8f0cf5d4c) * radix256 +
          0x95c72136e7c3ac34f56f64ee6414ab6fc95b725d1b3e1ec6b59bc674f1327d69) : ℤ),
    q :=
      (((0x2e6 * radix256 +
           0xa2378052ab2517718abb9f85c4ceaaf04eaa0f8507dc7da4b6a0c3fcfc8598cb) * radix256 +
         0x1579bdd0e7b816193fd4973ea1c073a873a70acae289ea1055efdca17d3c54f5) : ℤ),
    nUb := (0xc8db219a900c0a65da4942426d41e390 : ℤ) },
  { k := 158, b := 665, Q := 683, N := 4,
    uLo :=
      (0x2000 * radix256 +
          0x278000000000000000000000000000) * radix256 +
        0x494a8000000000000000000000000000000000a141d1fffffffffffe,
    uHi :=
      (0x2000 * radix256 +
          0x278000000000000000000000000000) * radix256 +
        0x494a8000000000000000000000000000000000a141d2000000000003,
    w0 :=
      -(((0x54397 * radix256 +
            0xa484f56d7238c656bf70bc50c2aaa293997cbc06edf80e7cf16e14587aee3ccd) * radix256 +
          0xf33ad635c9a88501bd53e4e601ec3deaf4638b3ea5b4274e4b288b681be529a) : ℤ),
    w1 :=
      -(((0x857e2 * radix256 +
            0x23105d2653506086027ece6b5d8d1ecb7af1e96f4c9e1d5adc64819cf51d4def) * radix256 +
          0xa64fd03b1c3df489e76d3a1027c75f3de93b3570c63f4f93d5c6e3de44cb9ec3) : ℤ),
    w2 :=
      -(((0xc3903 * radix256 +
            0x364fc06f6d178136992148e67fa2217b86016d27d6a0523998ee65d541d65f9c) * radix256 +
          0x371c1fb3fa8a5304d6dea007f1f3af217b0617999d888afcd78b43984c24909d) : ℤ),
    w3 :=
      -(((0xec72b * radix256 +
            0x86f8c5e6cbbfd119f4711bfafbc828b730db41e7e8b1754bf1641aeea6c14257) * radix256 +
          0x68babf960743e35afc0f07492ca7e1e6ec5bb98bb83ac586162cfbafade26920) : ℤ),
    w4 :=
      -(((0x54397 * radix256 +
            0xa484f56d7238c656bf70bc50c2aaa293996d8bb28c761fc452fd3f702cd87a19) * radix256 +
          0xebad2d72c7946a481fb74c10822a4ad51ca41eb14c55ad32533d8bcb5070d605) : ℤ),
    q :=
      (((0x3144a * radix256 +
           0x7e8b67b8e1179a2f430e121a9ae27c37eab190b7a952e27642e7e3dbf56a7565) * radix256 +
         0xdbe5442830109c2486c29b3b2281612a0313611f09822bfc0e3efb517f37763a) : ℤ),
    nUb := (0xd1fbfaa8a27ddd9a988320f6710bd96c : ℤ) },
  { k := 159, b := 660, Q := 678, N := 4,
    uLo :=
      (0x80 * radix256 +
          0x4f80000000000000000000000000) * radix256 +
        0x4a388000000000000000000000000000000000522aaf7ffffffffe,
    uHi :=
      (0x80 * radix256 +
          0x4f80000000000000000000000000) * radix256 +
        0x4a388000000000000000000000000000000000522aaf8000000003,
    w0 :=
      -(((0x5e18 * radix256 +
            0x9d1b744efe13c9311a8ee02c9ca05de9f626ef0d1f55f18a60cbaa3d8c1434d4) * radix256 +
          0x48e98cd278a96a30e09adea6a054c89dec0fc36c0e0a15a1ddc6a987db9b20e4) : ℤ),
    w1 :=
      -(((0x9523 * radix256 +
            0x8ca61398f497ae795818bf930dad987349ab8f841969556fc2a22c31ebb6d9ec) * radix256 +
          0x6becb6594217f823d613c66962edb8f6455df8825ac7921b9e32abadccc0a047) : ℤ),
    w2 :=
      -(((0xda7c * radix256 +
            0x767200175dab1fe09cb7af6b583731e1787832ffe9c555034bb36bdfde00167) * radix256 +
          0x399188d0b660908111248d6d63fd4bb028f8efc558f75219d1b030e9d50a36dd) : ℤ),
    w3 :=
      -(((0x10829 * radix256 +
            0x49c9e1a4d2d36e8c7a09ba377535581d582b3434d269535c02434317059e7bb0) * radix256 +
          0x2cf7fceb5a7e3996e3b90b60cc05a751b66467dfc5b3313a5542332e2de46f0a) : ℤ),
    w4 :=
      -(((0x5e18 * radix256 +
            0x9d1b744efe13c9311a8ee02c9ca05de9f626674c995011e215edfb3410201042) * radix256 +
          0xef11631233ae935a8e9db05163289ec6b6567890b88c9c083cb5b80fd172be41) : ℤ),
    q :=
      (((0x370a * radix256 +
           0xef8a9f49f683e5483d89df66710d3a8953d7b448ff00ee38882ba06ce5b65b61) * radix256 +
         0x1ea20bdbc5493a8917c9f25ff696875c5c7e5c4d54fd192e905d90f3dd50b576) : ℤ),
    nUb := (0xdb7745f88a6648b369596a48f400f3cb : ℤ) },
  { k := 160, b := 660, Q := 678, N := 4,
    uLo :=
      (0x40 * radix256 +
          0x1400000000000000000000000000) * radix256 +
        0x9650000000000000000000000000000000000053b96fffffffffe,
    uHi :=
      (0x40 * radix256 +
          0x1400000000000000000000000000) * radix256 +
        0x9650000000000000000000000000000000000053b970000000003,
    w0 :=
      -(((0x7732 * radix256 +
            0xd7d08218a3c1b1535daf2ee666384927eb55192649c9c4069ee2c6b9d01cb25) * radix256 +
          0xbf0bbe17d7958fadab587565f8bfc354dbf6e754827c85e33b473e3c65183bac) : ℤ),
    w1 :=
      -(((0xbceb * radix256 +
            0xa1170068d2b990a42ebd18a96911df712d5d111756406f41237c51e384f5fc61) * radix256 +
          0xba52c384f062aa495bfc48aa3ceeaf65d5144fd82afa186bccd021246de12398) : ℤ),
    w2 :=
      -(((0x114c3 * radix256 +
            0x6fac9d9afd53bc8de08266fce00deaa66ff7181ac7754c36396b820ad9d28de3) * radix256 +
          0x6a327292368a008ed287a74463d224c3b1b1e1559839742b6bea44490100f9fd) : ℤ),
    w3 :=
      -(((0x14e9f * radix256 +
            0xc6a88049425fbd540ae27a3c446c9393bf12bf90be801934b7a1e0f59486195f) * radix256 +
          0x1ef4e408196f07f9120d583ede72cca691fcd252ec94bfe66a0b5c55968128f8) : ℤ),
    w4 :=
      -(((0x7732 * radix256 +
            0xd7d08218a3c1b1535daf2ee666384927eb4fb972821fe5fcbf8a8bc11a66c25) * radix256 +
          0x44461ad94b7ab049c9c79843d687dcba34600a1d07951e584fe8d9657da22c63) : ℤ),
    q :=
      (((0x45b9 * radix256 +
           0x9399f847487d758ef8e225bb02ae5adeaedcb3eb3128645757c39540113a5e87) * radix256 +
         0x98553a4815ccc8bdb9cf5b1bbb69f6a82a3309e9e0789fb1589f7bfb349d3068) : ℤ),
    nUb := (0xe54fe9957139ec4edbd7254c40000000 : ℤ) },
  { k := 161, b := 660, Q := 678, N := 4,
    uLo :=
      (0x20 * radix256 +
          0x508000000000000000000000000) * radix256 +
        0x130640000000000000000000000000000000000554d327ffffffe,
    uHi :=
      (0x20 * radix256 +
          0x508000000000000000000000000) * radix256 +
        0x130640000000000000000000000000000000000554d3280000003,
    w0 :=
      -(((0x207b * radix256 +
            0x9012fc4ce5132377aa865c8af16b60e67f62cef3fc977f836e02e98401f0a11d) * radix256 +
          0xa2566dbf9fcd0c74cef4d0d4073d3917376b847e142db648c4ac4d113a426c1d) : ℤ),
    w1 :=
      -(((0x337b * radix256 +
            0xdaedff7c40af891f4ac108c3a9c0dad78626c372c7a09ba8d8dbdb28671be134) * radix256 +
          0x98a2a727dcccde6aa1b4c75d6c07d5e89e2524cbc0c195bffb0f0ae607754931) : ℤ),
    w2 :=
      -(((0x4b6c * radix256 +
            0x238cbc2b1e3c660b217f0426959a7b6c05574cbd7ded0376de5921a15d02e7ee) * radix256 +
          0x441fe053c1925f6e3d0c799a9b4e99d4037efa9508c0be76bb28e977d932a2c4) : ℤ),
    w3 :=
      -(((0x5b30 * radix256 +
            0xbc72d746ee08d24a18ebd482218f6da8366e86cb9165716d8f4e7b8d070193b2) * radix256 +
          0xc1c8eb277ee90bc78c5641fe01c0f7b6544bd4cc3f4580d8902175e9443cdd90) : ℤ),
    w4 :=
      -(((0x207b * radix256 +
            0x9012fc4ce5132377aa865c8af16b60e67f62c33cc808f9b313d9b1eb86471dd7) * radix256 +
          0xe6370eead09ad4050a627f413af75b781a205d0575ae3c314dff693129e47da8) : ℤ),
    q :=
      (((0x1300 * radix256 +
           0x4adb032f5b9c65a7a03aac38b85579f106cb3760b35eb69d4c64bc265f909ca4) * radix256 +
         0xe468554dfe0aa7964fad4e6ecaa053032df69121e181dcf4f1a9a2ab664ecfc6) : ℤ),
    nUb := (0xef88de71f09259a14860cb55112120f4 : ℤ) },
  { k := 162, b := 660, Q := 678, N := 4,
    uLo :=
      (0x10 * radix256 +
          0x144000000000000000000000000) * radix256 +
        0x2685c000000000000000000000000000000000056e5feffffffe,
    uHi :=
      (0x10 * radix256 +
          0x144000000000000000000000000) * radix256 +
        0x2685c000000000000000000000000000000000056e5ff0000003,
    w0 :=
      (((0x2c68 * radix256 +
           0xd20022cf78d14834dd9f7f14a23c32ad6f344bd6040ceff9588910890cbeca76) * radix256 +
         0x94ff53ba5de72e327230a996d872311c750f67a327c85eb250bc855cb9cda066) : ℤ),
    w1 :=
      (((0x4663 * radix256 +
           0x27646b87185b2c8366696e0528f8c189c624475e2097136efe5d2bbc3a620dca) * radix256 +
         0x65c6fa06654fd22665e6be55b544946060bfee078aead5beccf8ab43edf0e35a) : ℤ),
    w2 :=
      (((0x671d * radix256 +
           0x9552c3bcc15ffb6107d201303f7896a507acd1c09777b06c591dc2f1880cfba1) * radix256 +
         0xc4987f4c2662e0fe06444e914b5169b217d9116647384c19d8becacecd6fc2b4) : ℤ),
    w3 :=
      (((0x7cac * radix256 +
           0x504c8da334862e06d0e2478d0b092a25613cfc627471ed7cfd7ab73bfd6f3654) * radix256 +
         0xfb7a55be696c3341856b8fc41e76a5ef3e89748bf657e52d47d549c3dcfc8154) : ℤ),
    w4 :=
      (((0x2c68 * radix256 +
           0xd20022cf78d14834dd9f7f14a23c32ad6f3443d3cc593767ea359d8b4452a6f4) * radix256 +
         0x2fd36057794639d35b5eddef69ef8e7d7e800e9c96004508537fd0f90f88465d) : ℤ),
    q :=
      -(((0x19fa * radix256 +
            0x556448b79f89e44e88c9eef086bc8edc56f4fa3f84f6eb7f75357e2683c013a7) * radix256 +
          0x95311da49fff58aa78da14c1f8014a901a662c0a5eeaf0713ccc9a5c6b9b4aca) : ℤ),
    nUb := (0xfa2530c3f447adc552116d54c764d614 : ℤ) },
  { k := 163, b := 665, Q := 683, N := 4,
    uLo :=
      (0x100 * radix256 +
          0xa30000000000000000000000000) * radix256 +
        0x9bff00000000000000000000000000000000000b107baffffffe,
    uHi :=
      (0x100 * radix256 +
          0xa30000000000000000000000000) * radix256 +
        0x9bff00000000000000000000000000000000000b107bb0000003,
    w0 :=
      -(((0x5381c * radix256 +
            0xc3455e31007c5570969e5f99646d9ead86f8b51d85ffa98d305ae72dcf11f933) * radix256 +
          0x362f537832d475cab79ad656ff98e35702fdb1bd5a114c0463a6717f735a4ce6) : ℤ),
    w1 :=
      -(((0x845b0 * radix256 +
            0x1f60beaa8fe08ada55b5b8a68916bdf2cdec3b6b8611c3f23a7b136044203b7f) * radix256 +
          0x781a5cc85505ed90da882622a0f50331d49f62df592410c91c74f8967a7b5338) : ℤ),
    w2 :=
      -(((0xc1e5b * radix256 +
            0x582ab28e004634db8c509f3aad9575f3e91e83f176f3f5696aba4d2bed79bd4b) * radix256 +
          0xd19bcee2d70114029aa7e285abd7fe7e125392e6454609b51d3ab08879a161d3) : ℤ),
    w3 :=
      -(((0xea6f1 * radix256 +
            0xc60724abbd55db903def052a6e3de32319f568d3e8e71a37eab30e15d7b4e6f) * radix256 +
          0x73adf2690f3fff296e548be304570943d682e087c6879859ae04619da85d2914) : ℤ),
    w4 :=
      -(((0x5381c * radix256 +
            0xc3455e31007c5570969e5f99646d9ead86f83ca3e17868cc463e1b1d666ba354) * radix256 +
          0x4a83e73128eb66fe8c729287d31600e3a041461624a0e6f532a84755d398bed8) : ℤ),
    q :=
      (((0x30d93 * radix256 +
           0x5c1b60798f643569bf17590d24a91f45473f22a5ecf4be22a2dd93d422c826de) * radix256 +
         0xd4d6533b06a9d9fbdb98770de4738e4894573bd1e690713baa61766a97285679) : ℤ),
    nUb := (0x105280061c4684fdc21e9d541d9f66d7f : ℤ) },
  { k := 164, b := 665, Q := 683, N := 4,
    uLo :=
      (0x80 * radix256 +
          0x290000000000000000000000000) * radix256 +
        0x13bd400000000000000000000000000000000000b44dabfffffe,
    uHi :=
      (0x80 * radix256 +
          0x290000000000000000000000000) * radix256 +
        0x13bd400000000000000000000000000000000000b44dac000003,
    w0 :=
      -(((0x326e9 * radix256 +
            0x6cf627e71a01973b6a83fbea471b47bcd66a9d09186eafdbc791ef0ad1ff22dd) * radix256 +
          0xf27e1fb35997256b600a72432dfd596d646b7c6c966e5d48ad40d70a9138370e) : ℤ),
    w1 :=
      -(((0x4feec * radix256 +
            0xcb1d9e93dcc70b559663e45bd0c9e672f24a6c7739e8874e4ec8ed059eac188f) * radix256 +
          0xa11b1cf3b7085990cd1b754e4e583a87a94335c8ac42ed3ef04861fb15e5041a) : ℤ),
    w2 :=
      -(((0x75197 * radix256 +
            0x5a58cc6e9f6e20b39dbcf715bf39063722f8e7680184314ec525ed3fdf48ba3c) * radix256 +
          0xd932dd7b34733daa5eaef1ed78098ec36528dab9014a711dea1655d0603f9978) : ℤ),
    w3 :=
      -(((0x8d949 * radix256 +
            0xb19c58cbc439c6ae69c2e043f13358038f202445db2c591896b768779018acca) * radix256 +
          0x4568fbb6430ebc0efdd3cf049e7e9ba11dd8c47ea6f1a26ed98cd12950a96940) : ℤ),
    w4 :=
      -(((0x326e9 * radix256 +
            0x6cf627e71a01973b6a83fbea471b47bcd66a78a812f1d8bd1576c043e8e5b49e) * radix256 +
          0x6546f9edfcfd190176849367fc0d0533288528187a5938cfa2e4a3c05dd68af9) : ℤ),
    q :=
      (((0x1d803 * radix256 +
           0x5e2776acc2c5741a2bdfe87189ae9eb61bf6c8b343505bd5010c32ed5666ea7e) * radix256 +
         0x871b2ce32da0747766deb0dbb1d7c83624274bb6b3a7c8189caf51babc3ca36c) : ℤ),
    nUb := (0x11094812038e8356841c7c05509379a00 : ℤ) },
  { k := 165, b := 665, Q := 683, N := 4,
    uLo :=
      (0x40 * radix256 +
          0xa5000000000000000000000000) * radix256 +
        0x27f6000000000000000000000000000000000000b79de0ffffe,
    uHi :=
      (0x40 * radix256 +
          0xa5000000000000000000000000) * radix256 +
        0x27f6000000000000000000000000000000000000b79de100003,
    w0 :=
      (((0x55c81 * radix256 +
           0x9b9043a248d274f85673cd4bfe8a604684ea41c00d495fa9d55529fde3553675) * radix256 +
         0x9afcea73aa9fea58abb64c92b1cf6e46b6ae4ff1b3846b69892fe2b107243f9d) : ℤ),
    w1 :=
      (((0x87f5e * radix256 +
           0xf8ebf00bffe7bfe9e699d41625de1d5e26ee19589d468209e3d29af6b8b54e23) * radix256 +
         0x8f331e40b9377129a35877780ac6e2dedf5d12b151b8bb9228ea0b45a4809e20) : ℤ),
    w2 :=
      (((0xc72dc * radix256 +
           0x636889b8a481e8232d040d83ecaf6681976a2cf1d8057f7dc729bcc0ab73e89c) * radix256 +
         0x47faba6a788457c3528b14ad7ae3c886333cf58c4213a888b0e025be1cbbf535) : ℤ),
    w3 :=
      (((0xf0d1c * radix256 +
           0xbd1c660e164c8e7e576f128b2daa63bc31e7ec1fd8a6dcea6e9be0a826f5a459) * radix256 +
         0x40fb68f1851bb71062ac8ea0d520245484f3a87e620d56943b3c22e1565e2b74) : ℤ),
    w4 :=
      (((0x55c81 * radix256 +
           0x9b9043a248d274f85673cd4bfe8a604684ea22cf9eb0dacbb0251bfec3eb934a) * radix256 +
         0x7056dfa50e87aff75ffc75a4e6389077713e6ba45e714e9cc6a290a74b83af43) : ℤ),
    q :=
      -(((0x322dd * radix256 +
            0x5d5bac69b7154af1902606ca2753bd17a217805ed63c3a325a5bab14cb2a7071) * radix256 +
          0xdb7bc6ae8c125e2856010dbdcd1fbf7ae5456156255e1b71d3ccffd532a99f7) : ℤ),
    nUb := (0x11c6dfb3218e1104dfd1b4ee1cccae5a1 : ℤ) },
  { k := 166, b := 665, Q := 683, N := 4,
    uLo :=
      (0x20 * radix256 +
          0x29800000000000000000000000) * radix256 +
        0x50e4800000000000000000000000000000000000baf869fffe,
    uHi :=
      (0x20 * radix256 +
          0x29800000000000000000000000) * radix256 +
        0x50e4800000000000000000000000000000000000baf86a0003,
    w0 :=
      -(((0x65408 * radix256 +
            0x3a77691ec61a03de4681aa554418bfadaf7557029ecf13b58fa1f71e86c88ba5) * radix256 +
          0xcd71479d3a4b6872b2488106a8b647aba6e840f9a5ca782c2ed68c778b802062) : ℤ),
    w1 :=
      -(((0xa07b0 * radix256 +
            0xb0a288535635b439d40b3e2dfbf92a60df9555d0c21257a5495a6ba644f83fa5) * radix256 +
          0xd2e1f2bbe9db1175a94b95f9243eebd7b903a4fe420c526fee3d30b2a697ea59) : ℤ),
    w2 :=
      -(((0xeb199 * radix256 +
            0x200f019412475d0ef432df5fbba1294f9d355832c565251356ced9cfffcd829d) * radix256 +
          0x7caaaab9d4b34cf0bc05fd70d444289bde3852231ba31fb20ffcde41875815d2) : ℤ),
    w3 :=
      -(((0x11c401 * radix256 +
            0x55514a1b5d54713c854d4771f473ef94d84ed5e43ee8ad19fb6f4fde153021d0) * radix256 +
          0xd58769ca4033c45e07a7fbeba7f0351d46a2721e93d19e4a195ce6849595e0ee) : ℤ),
    w4 :=
      -(((0x65408 * radix256 +
            0x3a77691ec61a03de4681aa554418bfadaf7544c032179293d2909683bb0f3711) * radix256 +
          0x13124433359772bfb450e1b8385445493fba63718737c0e896a55ce597a96e2f) : ℤ),
    q :=
      (((0x3b3a8 * radix256 +
           0x762b1f34901bb05b8d8993d8b7e06ab3302bab45a494d28199d48cd3fd0171c0) * radix256 +
         0x8184849106a4cc3d18cb086c3109c72b06e49dfbe8ad75b738976bac6c2a4e55) : ℤ),
    nUb := (0x1380ffdbb20f2e8024251984a00761300 : ℤ) },
  { k := 167, b := 665, Q := 683, N := 4,
    uLo :=
      (0x10 * radix256 +
          0xa700000000000000000000000) * radix256 +
        0xa3bd000000000000000000000000000000000000be5d56ffe,
    uHi :=
      (0x10 * radix256 +
          0xa700000000000000000000000) * radix256 +
        0xa3bd000000000000000000000000000000000000be5d57003,
    w0 :=
      (((0x39aa3 * radix256 +
           0x8d84f990b17f59ab0791784cda32b453a6777edc419a488fef6d5b358964c92d) * radix256 +
         0x497227d8a0571d948154f5419a24f67448d90521b0f7a1ace7df5908941d03a8) : ℤ),
    w1 :=
      (((0x5b659 * radix256 +
           0x181318faa28d157ae86184bc97adb0649b594889c47349f7351510fc40ffa4d9) * radix256 +
         0x12b443135abebd0b02dd3235a7329c1ce000466751f5b919caa2bc4eb34d3007) : ℤ),
    w2 :=
      (((0x85e4d * radix256 +
           0x170776fb3c7580c38df18e59306eb35eb41228fd2e32b9d71341ee27f247376c) * radix256 +
         0xf657b43790e6aca97f14309bd127ae183be847b3d4ff76e7ec110e383e32f492) : ℤ),
    w3 :=
      (((0xa1e2c * radix256 +
           0xbf6c8c76a098622adba7ce842ae30417014f19aa4dbf7e35c8a01fb95ddc9762) * radix256 +
         0x9eafa1f778c3bd970995b3dadcb84070f4af3c882aab6f0193673324772ba8e3) : ℤ),
    w4 :=
      (((0x39aa3 * radix256 +
           0x8d84f990b17f59ab0791784cda32b453a67779a92b732ff1233c10d268ed8fb0) * radix256 +
         0x61cabb67e83c7125bc1bd41d7fdd24f3c9ae531482cdaba6234e46cca55f208e) : ℤ),
    q :=
      -(((0x21bb5 * radix256 +
            0x8a8e1f69f10dbbcfe0d00c6fbd7afc10f4e521df17fed78bf2b18edeeef5d603) * radix256 +
          0x759ddbbbd0e650f10f4bb781cf9c0724a4b41ff7753c9c737150b83d16aa1c26) : ℤ),
    nUb := (0x14576421968b488580b0f1c7b2110e81e : ℤ) },
  { k := 168, b := 665, Q := 683, N := 4,
    uLo :=
      (0x8 * radix256 +
          0x2a00000000000000000000000) * radix256 +
        0x14b68000000000000000000000000000000000000c1ccb7fe,
    uHi :=
      (0x8 * radix256 +
          0x2a00000000000000000000000) * radix256 +
        0x14b68000000000000000000000000000000000000c1ccb803,
    w0 :=
      -(((0x18dc5 * radix256 +
            0xa495ad1c7e83f593cdd9f4e3bfca7e7687dc110435563f4bb2d73597d616613d) * radix256 +
          0x3375178ddec9880b5c2fc0feee6702cb89b5112cbe93382ec72d02c5f705d52e) : ℤ),
    w1 :=
      -(((0x27674 * radix256 +
            0x2a5c6626e0bfacbf1d57ac4d2e0b2e4688ded53e618f2b53789870b41d86312d) * radix256 +
          0xb2f94c113537bb29d259aaf61f86c64c1a08bb728d83d17a803fec2f85c2327) : ℤ),
    w2 :=
      -(((0x39b99 * radix256 +
            0x1bd7db78378d57bb53008f142fbcf062335bcc22037a1c446b150efdd9889f39) * radix256 +
          0x245183b6a0e36bc64c97a9d37f07bd5b4e4bc1a2dda73fee2b459d5b2d7abfef) : ℤ),
    w3 :=
      -(((0x45caf * radix256 +
            0xf300d7b1771de2a02988b0897f2c8cc1e8c7fd938b5cff0fc7f90d081792c08a) * radix256 +
          0xe8f3229435cd1e2dc62320fe56cd48d12544cb76e7566fcf9f04b4e7c7ce634b) : ℤ),
    w4 :=
      -(((0x18dc5 * radix256 +
            0xa495ad1c7e83f593cdd9f4e3bfca7e7687dc0fe546c6c79b335287db99c394ba) * radix256 +
          0x2e756bf0446a6996098a7484ec7d69f8b76a2f947d6bfaa22cb989c57b53aa00) : ℤ),
    q :=
      (((0xe8ae * radix256 +
           0x85c6b90a623bb72b4f7db7696e40afd001037de938660b3fa09da941fbaf7e0e) * radix256 +
         0xbe83e1861ac2c8a6afb5f8a8742fe2079859e36f6e4de0beda8eac46dbc2205e) : ℤ),
    nUb := (0x1535a01eff36f6396a455a1e541400000 : ℤ) },
  { k := 169, b := 670, Q := 688, N := 4,
    uLo :=
      (0x80 * radix256 +
          0x15200000000000000000000000) * radix256 +
        0x53d700000000000000000000000000000000000018a8d39fe,
    uHi :=
      (0x80 * radix256 +
          0x15200000000000000000000000) * radix256 +
        0x53d700000000000000000000000000000000000018a8d3a03,
    w0 :=
      (((0xddd5d * radix256 +
           0x77025e9adf2dc38f426aa83fbb2f662da48c026f9767bf1a6575c1d792c3a074) * radix256 +
         0x2ab8383deb212c7ddcacf3e16b235eb1eb36deca3712bbfe81d5a82a295c0667) : ℤ),
    w1 :=
      (((0x15f99c * radix256 +
           0x4eff6d00bc8fd45aa6b7abb0ca89c0075ad8bc749b6b82e388bff8bdfb5995c6) * radix256 +
         0x4239ccbb162bcfc1047edd21c53fb306513e45d11ebd3c452707de3f9e13a6fb) : ℤ),
    w2 :=
      (((0x20315e * radix256 +
           0xdb96f02c91f5d3e774ef237c97bbd0f7cce450fbed63824d92db90e900639cb2) * radix256 +
         0x752d6f72a3cc0147044f2d1577e9a0201ebe084867f0e4cbf8b05c728d9c8279) : ℤ),
    w3 :=
      (((0x26ec53 * radix256 +
           0xdc01698782bcc506c9cd23167a6a9ee2d30589cdbee6b9be1e22ce577e9fafb2) * radix256 +
         0xd3283f2874c4932839e23c434868c49e41d36834591f9c48cd03c570de46cd3c) : ℤ),
    w4 :=
      (((0xddd5d * radix256 +
           0x77025e9adf2dc38f426aa83fbb2f662da48bfd6f6db6d0befcd49b471f18739a) * radix256 +
         0x5b8357b3ca23034aa68774aa40f94d88ffb671af3d974a3262da7ee4b79f6013) : ℤ),
    q :=
      -(((0x81c3e * radix256 +
            0xd7fd0e65dd6210cb644d03710f5a59d9b64ffb757ddef1f696df52470c072874) * radix256 +
          0xfdee6e6aa5d866bf69ed834c1d89c26a850707e21fb677ec5dd73157d04bb951) : ℤ),
    nUb := (0x161bf0a96f6942697301342c03c39f542 : ℤ) },
  { k := 170, b := 665, Q := 683, N := 4,
    uLo :=
      (0x2 * radix256 +
          0x2a8000000000000000000000) * radix256 +
        0x54d58000000000000000000000000000000000000c8cb14,
    uHi :=
      (0x2 * radix256 +
          0x2a8000000000000000000000) * radix256 +
        0x54d58000000000000000000000000000000000000c8cb19,
    w0 :=
      -(((0x3358a * radix256 +
            0x9176559c4c0bb0785a1053204b5a4718c70651dc81f1b7388ebf8cb20ad6fe8e) * radix256 +
          0x98853c188007f25afa7dcdab3126ed2f1576e1027eb70c6723f4fc6a64ec4d24) : ℤ),
    w1 :=
      -(((0x5161c * radix256 +
            0xb437750033436ab48fe3a3e7ed13f7f1d5329f6611788f7443049813a1b60515) * radix256 +
          0x75ff6eceef109492898d61cbca9563dcc8012b70136e4bfa83fd22a8a3ed582) : ℤ),
    w2 :=
      -(((0x7738f * radix256 +
            0x4e0082b92fbac0f99bd3c980266545cd29b128e561180802b498dc4897da0a97) * radix256 +
          0x795a967d4ea64711b35a81f7dcc63ca3d2d3343ae64d7ecc9dbb13b3d2a2d025) : ℤ),
    w3 :=
      -(((0x9025b * radix256 +
            0xa3645b443eaff28286c275d867f23136fbc74301310ea1ab4aeb44f8e7cb4413) * radix256 +
          0x80a26a7465154288e7cb9cc2cf6485e7a54484876e184e6943aaea37b5393d3d) : ℤ),
    w4 :=
      -(((0x3358a * radix256 +
            0x9176559c4c0bb0785a1053204b5a4718c70651485a789be476e6f2c9651dfc2f) * radix256 +
          0xe99c1a2822277d03a6b108c0d1bcbdcdb02142fce884da31581a2b452eef2830) : ℤ),
    q :=
      (((0x1e092 * radix256 +
           0x22c11f63e737ba3c35d350c7a1b9b0d90e2cae92148313a4a7cc836b76603e89) * radix256 +
         0xa835f541eaeb4a90c8e5d57ec10ef4f5cdf390e7793264edfa2488db10229e4c) : ℤ),
    nUb := (0x170a940da78541114d3ec61b77dbac500 : ℤ) },
  { k := 171, b := 670, Q := 688, N := 4,
    uLo :=
      (0x20 * radix256 +
          0x1560000000000000000000000) * radix256 +
        0x15756000000000000000000000000000000000000198b464,
    uHi :=
      (0x20 * radix256 +
          0x1560000000000000000000000) * radix256 +
        0x15756000000000000000000000000000000000000198b469,
    w0 :=
      -(((0xac2be3 * radix256 +
            0xa3453bae5b3af92059336d1e65de0f4c24bee850f41b89fd2de6ee4d3158184a) * radix256 +
          0x1d22dea79887b8777be9c8a4b00047c3820f94292e3758e34206f06893e1929a) : ℤ),
    w1 :=
      -(((0x110e2a1 * radix256 +
            0xaf7b3eec137205315f238509982606ceb4273742048382e5e74ec1079eda9629) * radix256 +
          0xa641d1b5c313273ae84b27623f360d08d384ec251c97fe7474b26e284c24b8ed) : ℤ),
    w2 :=
      -(((0x18fc50b * radix256 +
            0xa387002d894545964841dfd73a6e93cc607f893c6e83f2d1606f5ad143480996) * radix256 +
          0x7169a63c2c3114d75ec702436a1e1561a76d6ccfbf2855cacffd10625012cb65) : ℤ),
    w3 :=
      -(((0x1e358aa * radix256 +
            0x1dd8c556cccebb5a0405cb7939f727806987ed363e87c725d1e2a5826fe0145e) * radix256 +
          0x7cb3d8b4db24f6f53819251cdf30e0de0d3b0daf57d0b1f441a008b0014ae7f1) : ℤ),
    w4 :=
      -(((0xac2be3 * radix256 +
            0xa3453bae5b3af92059336d1e65de0f4c24bed8cab309fba9935036b14a268cb3) * radix256 +
          0xee629f7718d2dfab2b57be3e00df7a1e97f42d81eaddf450bddf5458c198eca2) : ℤ),
    q :=
      (((0x64b6be * radix256 +
           0xc36033db8370c1105f017eb3247f7828f72896544a3bea8935f761cc0272027) * radix256 +
         0xabc895024e5d27c6e160f6f4a747d37d992668b0554adf9e719214e70ec548d3) : ℤ),
    nUb := (0x1801ca16628ae6f6855a28053052c3876 : ℤ) },
  { k := 172, b := 665, Q := 683, N := 4,
    uLo :=
      0x800000000000000000000000000000000000000002b000000000000000000000 * radix256 +
        0x15b5c0000000000000000000000000000000000000cff2,
    uHi :=
      0x800000000000000000000000000000000000000002b000000000000000000000 * radix256 +
        0x15b5c0000000000000000000000000000000000000cff7,
    w0 :=
      (((0x71df1 * radix256 +
           0x3e4157270fb465e04aeb52d8be258511a9d3fac7786648260a0eef1eb248c94d) * radix256 +
         0x4ab7370d6c5d92a190d077a631973cc495e8a27045875b9dd93056116e2e5ad0) : ℤ),
    w1 :=
      (((0xb47b5 * radix256 +
           0xd7133b3dfd78ea84e78280007f92be941ef098a5c52ba67891831f1aec4592f8) * radix256 +
         0x7322c86198cd23361d8ef3abc2b933392d5788a028a6e1d072fc37e0187e0255) : ℤ),
    w2 :=
      (((0x10866b * radix256 +
           0x4d07212c54510a5511fa8bd923a0e6e150086b33714430963446a9aa08016c87) * radix256 +
         0xc8ceef3d61f0cb6f2e00106a1f255965f690cdcf56169268d6899ec824761708) : ℤ),
    w3 :=
      (((0x13fad6 * radix256 +
           0xbe4e956205ce1d868050f2563f7e17a0710520149aba95259d599e00ff728fca) * radix256 +
         0x6874ecd9bdd874e7393a3de20e216678946f5bf1099738bf815f09625234ce7a) : ℤ),
    w4 :=
      (((0x71df1 * radix256 +
           0x3e4157270fb465e04aeb52d8be258511a9d3fa7554578831e2fdfd4757812e77) * radix256 +
         0x9939ff6ec523d0045b60cbbd1ff88529541c2553f6a362d3d343c40216c086a0) : ℤ),
    q :=
      -(((0x429c4 * radix256 +
            0x98d1e416edc484a49c972d27c16d3982751cd44edd3696786baf230c0ef1bd4b) * radix256 +
          0xca68c37a5662375accfacd8f657a29433df220fb2e16a6d7e206df910690d380) : ℤ),
    nUb := (0x1901d41328329fa6b01f15d64385d8000 : ℤ) },
  { k := 173, b := 670, Q := 688, N := 4,
    uLo :=
      (0x8 * radix256 +
          0x15a000000000000000000000) * radix256 +
        0x57da00000000000000000000000000000000000001a72f,
    uHi :=
      (0x8 * radix256 +
          0x15a000000000000000000000) * radix256 +
        0x57da00000000000000000000000000000000000001a734,
    w0 :=
      (((0x763b8 * radix256 +
           0x1f005478c3145eaa677c50cbc493815a94949d12534f1f8e5abbd8f7b2443dcc) * radix256 +
         0x8d7c5703aacafa5f1cace412eb6a9b295dc6412dcad491fee794fc3ec5e48c4b) : ℤ),
    w1 :=
      (((0xbb64d * radix256 +
           0xd4eff1fe23597f306a3a6ec890602d1e484301024bba9352ad0c2fc6b66e172e) * radix256 +
         0x22a41af536d197710b9654b07f3120aac5ba8cf26a4c659dc4ddcd816a6a041f) : ℤ),
    w2 :=
      (((0x11286f * radix256 +
           0x9e75209f59d54a5461d1550eb2e9a2a771b130f6c06bbce7282e25979eaf1e1d) * radix256 +
         0x1fea8c8c9741542d452a7dad2be87242d3a0ba41e5ee27bb50e53c99017e3416) : ℤ),
    w3 :=
      (((0x14beba * radix256 +
           0x2e7ebc3910d56f7f4f46d017d6f7cf8bae0c6d92efb56ad1be8b087e8ad5985d) * radix256 +
         0x2c4f9b95e3342aabc8eea07fee251c1e05b22fc11fac1fd3b92ba9a2ff800267) : ℤ),
    w4 :=
      (((0x763b8 * radix256 +
           0x1f005478c3145eaa677c50cbc493815a94949ce7ae9d01bf41fbc4d47445b53f) * radix256 +
         0xb7fc731d58507c19bace005e495f6af3366e6f9ffc9ae504d6151c823671e6df) : ℤ),
    q :=
      -(((0x45295 * radix256 +
            0xb5ef9d856045208602be1dfccbccabc3b3ae805dc47f532a27b318f85884e1ef) * radix256 +
          0xea6a5d7dddb020cfaf3493d5ef7ba7a948e774fc3fdd7ebe38c49398d645704d) : ℤ),
    nUb := (0x1a0af4df33b2bfc0666a7faf13e4ea1da : ℤ) },
  { k := 174, b := 665, Q := 683, N := 4,
    uLo :=
      0x2000000000000000000000000000000000000000002b80000000000000000000 * radix256 +
        0x58de80000000000000000000000000000000000000d5,
    uHi :=
      0x2000000000000000000000000000000000000000002b80000000000000000000 * radix256 +
        0x58de80000000000000000000000000000000000000da,
    w0 :=
      (((0x33e94 * radix256 +
           0x4da869e8a92afde7a43eb3c08584d59a4ccb98139b1fe92706092197a3bff021) * radix256 +
         0x48f873dccf1753ce52293dcaed0a9090f783bd6cf277140b2cff95cd65a3d99e) : ℤ),
    w1 :=
      (((0x5246f * radix256 +
           0xe32cddd857843eda3a2c072cee2605034b8e7cc8d7ff28acc65dde4a7cc75344) * radix256 +
         0x24c2b278a082c15c95d09b860b3aa8cb67eaf411309eb0cf62682bf6f7be3fda) : ℤ),
    w2 :=
      (((0x7888b * radix256 +
           0xa19e1f68221ee45e7a22c116e8d42070cc47e01b2bae30018d529648558ef740) * radix256 +
         0xa23c4ffa3651e6e7edfb9e4df322ad73ccdee81118989a94eff48dbb4ef42db2) : ℤ),
    w3 :=
      (((0x91bbb * radix256 +
           0x1d2de0d85197d9a0f4d4eb7399b69e9cf8abafcf2934de6af56971a735a6c331) * radix256 +
         0xc3d916b09ee13418495cf2e3f727947d81a0a72308f9966334625df6eafaed1f) : ℤ),
    w4 :=
      (((0x33e94 * radix256 +
           0x4da869e8a92afde7a43eb3c08584d59a4ccb980a3e94502b146e0695b4975cae) * radix256 +
         0xef30fecbcd628f12da39f3079ad46f4fe03045ea0e03bbdaf9fcc3c2b725521f) : ℤ),
    q :=
      -(((0x1e5db * radix256 +
            0x958473efae5940f295ed536c68a12f68fec2eafc4bd0d5cd6eac83a98de79826) * radix256 +
          0x65351458a0f8af48b488c7a1de0e323eccf9f6e73b002494e971e8f0e78a9813) : ℤ),
    nUb := (0x1b1d70e86f4df16f668c32b199a945f00 : ℤ) },
  { k := 175, b := 665, Q := 683, N := 4,
    uLo :=
      0x1000000000000000000000000000000000000000000af0000000000000000000 * radix256 +
        0xb3c900000000000000000000000000000000000000b,
    uHi :=
      0x1000000000000000000000000000000000000000000af0000000000000000000 * radix256 +
        0xb3c9000000000000000000000000000000000000010,
    w0 :=
      (((0x51493 * radix256 +
           0x2322090b1e19700006b76dc7554414b990d6306c6db2ca0795afe139a1ad7fb8) * radix256 +
         0x974959388c2d5cd8b722760678d7a6ff942f803627cca060a30bd53b91f1605c) : ℤ),
    w1 :=
      (((0x80d5c * radix256 +
           0xba2cb797cdea3f1bc252cf5fbde08b5a91ab10b9e0940d7e2b672619e652a671) * radix256 +
         0xa70fb20a2f2808108f8887cd225b3291f750bfe0f42840e0a2946d94b71e4936) : ℤ),
    w2 :=
      (((0xbcbd7 * radix256 +
           0x4fe38533785b43aa095dcf8ecede22e73e6d8c00468f45881128b90808779d8c) * radix256 +
         0x7dacb96a9792f464bde45b8024034eaa613a79fd85e248800c246e9ea98194de) : ℤ),
    w3 :=
      (((0xe432c * radix256 +
           0xc8d5ab564ce15d118289c7a43c08080d860011e2e6949b961675c20f6b37083f) * radix256 +
         0x5e2faf4561ecf8db417e8db1e4633832b3a2edae27bab22ace13daefd5eadfd4) : ℤ),
    w4 :=
      (((0x51493 * radix256 +
           0x2322090b1e19700006b76dc7554414b990d63065195d9afbee6bf066ca125d83) * radix256 +
         0x32d5fb590fb821c163c1a448133f4cbbd5a487f7bcd5fcc0b6c6af847f4a7dbd) : ℤ),
    q :=
      -(((0x2f8c9 * radix256 +
            0x970aae8cafd0cf1bbb9b6198689c76a100d4e53eff0053fd66dfb315b09ce411) * radix256 +
          0x7aeba98e3f61db9fcde90de6eeaf5a8dccaa5e816a905abaf4dc78fd5f8e8004) : ℤ),
    nUb := (0x1c398e3684c9b90433f4f436ec1d9308e : ℤ) },
  { k := 176, b := 665, Q := 683, N := 4,
    uLo :=
      0x8000000000000000000000000000000000000000002c0000000000000000000 * radix256 +
        0x16baffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000002c0000000000000000000 * radix256 +
        0x16bb000000000000000000000000000000000000003,
    w0 :=
      (((0x67e9f * radix256 +
           0x6c3841e242c750ff8a365143fba2d441a94b15d50a822ca76f1fad0f36adf98c) * radix256 +
         0xf300e70df09f40f078b01d22f57b1b559699c5e6e9011dfb22d4de1ac59d0cf) : ℤ),
    w1 :=
      (((0xa4b31 * radix256 +
           0xd81af080c5c174eb77dc31f4f5543c636f33426a4387db40442b7e320995cdad) * radix256 +
         0x37de437e2e98202f73d4cf280eae11a58cd23362153aeaa679092bc631109701) : ℤ),
    w2 :=
      (((0xf147d * radix256 +
           0x8efa9dd83d0e9efd21ce410a22837716e3d19e93303e953ebd07511b9aa83ae6) * radix256 +
         0x4f86e3ab6975c349e99a93fbb5e14f5d5bf6fcba8216ffb292a3481ace15a2d7) : ℤ),
    w3 :=
      (((0x123b92 * radix256 +
           0x78373ff336acc5c99d9f1c5733e7f1be08a145decfbd64ba2dbadf3b704b4adf) * radix256 +
         0x299e3999feffe3a645000cade20abc1063e5b96b1e330f2597e98c9489c294b9) : ℤ),
    w4 :=
      (((0x67e9f * radix256 +
           0x6c3841e242c750ff8a365143fba2d441a94b15d05b2e00c5c6d339ee2f684d6c) * radix256 +
         0xf2e2164d07131ab782b262b3758b25ca620dd6996f2072bc8280586bc4226676) : ℤ),
    q :=
      -(((0x3cc92 * radix256 +
            0x6be2ae9e82fa23ebeda5e0b0f9b16821c5e82fc2d474c8ae00e895e0172b97e6) * radix256 +
          0xb192e008d158f28019c0b6e88ba6049064a6948d48a56cc405c21282976869d2) : ℤ),
    nUb := (0x1d5f947202ec2f8f8dbd6963b60000000 : ℤ) },
  { k := 177, b := 665, Q := 683, N := 4,
    uLo :=
      0x4000000000000000000000000000000000000000000b1000000000000000000 * radix256 +
        0x2dfa7ffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000b1000000000000000000 * radix256 +
        0x2dfa80000000000000000000000000000000000003,
    w0 :=
      (((0x9b9b0 * radix256 +
           0xbe9c76338a6075442f572511095302f230db73bcc0283c7705f53669a7a73c95) * radix256 +
         0x2a20eb37c6a289a40238e8f7a5ea771db9dd719168da9e3126453f18c382e69f) : ℤ),
    w1 :=
      (((0xf6a10 * radix256 +
           0xe12c594531094bd8cbda282524d9308d5fc4fed031ba289e457448b656a251dd) * radix256 +
         0x239a57d926a544c0f592da63cd4517bf9c10fa7dcadd778416013646468243f4) : ℤ),
    w2 :=
      (((0x1694e1 * radix256 +
           0xd1c4a551f125f2b393f9da454c292a3b0bc0479dcc4f53afcd70980404821f58) * radix256 +
         0xb72d6fae05b5100b9df459a70004fb03105bf7ed6e8a43e377596aee4946c494) : ℤ),
    w3 :=
      (((0x1b4d71 * radix256 +
           0xd2cae977613b32913d43e6cc8546317896d8109688dd485027ce94af5c6d0e51) * radix256 +
         0x274076bbf7b9a61b44c51df2a0a90639fe515a012727977ad243b0b41aba562a) : ℤ),
    w4 :=
      (((0x9b9b0 * radix256 +
           0xbe9c76338a6075442f572511095302f230db73b93e30f0988516fa1f2cbfae0b) * radix256 +
         0x90bf14dce3d8b47beaff8cf9863f2433f9e4bcba31b7811967e08c7e3ef86101) : ℤ),
    q :=
      -(((0x5b060 * radix256 +
            0x228fe311a6a8d6949c8303141b862d9b2ee98d781e4c5aa1d720351ddfa3007f) * radix256 +
          0x4ae502a41c62d522571c6c5e6fdef802a0ec1126e07d6475e62ac0c21f8c411f) : ℤ),
    nUb := (0x1e8fcceb9820116a149225134086d3cb2 : ℤ) },
  { k := 178, b := 670, Q := 688, N := 4,
    uLo :=
      0x4000000000000000000000000000000000000000000590000000000000000000 * radix256 +
        0xb9fefffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000590000000000000000000 * radix256 +
        0xb9ff00000000000000000000000000000000000003,
    w0 :=
      -(((0x121e20 * radix256 +
            0xb97f280a9c5883d77062eea21929490f8b0fe36d76c20bbcb5f5c62e39948d7e) * radix256 +
          0x220c19230dda36530a3f30170069f83e7fb2ad34eea86b3890467c9b1c9058a4) : ℤ),
    w1 :=
      -(((0x1cb742 * radix256 +
            0x392b248fe7185184ade65eceaea99a1b190d4dcf8c76043c3d5f618f4ba9b487) * radix256 +
          0x5fb401c00e2046ad481b2bd3a4f97df83ca00a5b844c3063f2e0569ac99138af) : ℤ),
    w2 :=
      -(((0x2a1166 * radix256 +
            0x39a7210590181e055f226c7e019388472a3028c23a84bae43b2d27b0854e51e9) * radix256 +
          0x143666e09c3e480c89e9da208cb50343a21bb623bbddd3440d98378d3f1934b9) : ℤ),
    w3 :=
      -(((0x32dcde * radix256 +
            0xf975cf2758ee7f23aa820f0d4d79ed19aa46bc80f849a15e2e0f96d64cc16f41) * radix256 +
          0xcec99ed96d109fe2644debb8eeb4793845c87642ac73da85d35865c7c8bdef34) : ℤ),
    w4 :=
      -(((0x121e20 * radix256 +
            0xb97f280a9c5883d77062eea21929490f8b0fe36a32551e015886d724c41c42db) * radix256 +
          0x9904c1e15785273c5fe54b612375974d7e886e84ff784d2fe7d00aac0b7a6968) : ℤ),
    q :=
      (((0xa9921 * radix256 +
           0x7fabfc854abfcdad3d83702c9580510b8dfd6ca009c86f66a488f789584b0891) * radix256 +
         0x4506c8b4734ec03d3c4a7c3ed5ba744d430b4ec0768ee25204ab078a8a24c1a3) : ℤ),
    nUb := (0x1fca82a3625e3e9078913610c08faf100 : ℤ) }
]

private lemma certs_149_178_ok :
    checkFiveDBatch 149 178 certs_149_178 = true := by
  decide +kernel

/-- For $149 \le k \le 178$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_149_to_178_le_620 {k n : ℕ} (hk_lo : 149 ≤ k) (hk_hi : k ≤ 178)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 149 178 certs_149_178
    certs_149_178_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
