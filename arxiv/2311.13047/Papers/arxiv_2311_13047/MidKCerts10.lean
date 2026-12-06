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
# Certified 5D LLL Bounds ($n \le 620$) for $329 \le k \le 358$

Verifies 5-dimensional inhomogeneous LLL certificates for $329 \le k \le 358$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_329_358 : List FiveDCert := [
  { k := 329, b := 700, Q := 718, N := 2,
    uLo :=
      0x2000000000000000000000000000000000 * radix256 +
        0xa47fffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000 * radix256 +
        0xa4800000000000003,
    w0 :=
      -(((0x14432addf420 * radix256 +
            0x26a79f4a3ce784b05c9407a4ad9488c3b30b5d56f8be1d0a36555d039124b620) * radix256 +
          0x6d9a6d87b1b5d50451d7eb7a4efa697dfab02a387d5917404462a75b15a233d8) : ℤ),
    w1 :=
      -(((0x201d7744b2eb * radix256 +
            0xe1644db0ab014632713fb6573e6772fa87e3ee9269b452fe0b3bfa6ecd776c0d) * radix256 +
          0x90ca3c0a9919d3f1d5a890091837f3a169975bdc10fc70a01b3a1784ce067efc) : ℤ),
    w2 :=
      -(((0x2f0c3ad65aa4 * radix256 +
            0xa3d5f9fc77431958abea5abbc1de3449bd6d922249237834dc7d13ecad74eba) * radix256 +
          0x4dd22e257b257d36aafad2eb4f53e0fc57e4b86dbc1dbec896d18e446056f6ac) : ℤ),
    w3 :=
      -(((0x38e2385684c8 * radix256 +
            0xea28826e1d693394f1843b1d82f748e8bf9ae929ad8f2387eded37878ab13fcf) * radix256 +
          0xef46f6902a741ee4aeddfad01931b1f2e23821fcaecdf0e1b81bbdff402512b7) : ℤ),
    w4 :=
      -(((0x14432addf420 * radix256 +
            0x26a79f4a3ce784b05c9407a4ad9488c3b30b5d56f8be1d0a36555d039124b620) * radix256 +
          0x6d9a6d8062d5c8a46db4b36d6040016e1dc0ab805dda7a9874cc2334028b65c4) : ℤ),
    q :=
      (((0xbda4c66becb * radix256 +
           0xbabcae666e19c18214abaeb290d2ea36d4d8913b70f635f3d4e69d6b3c52b5ed) * radix256 +
         0x232fd7d637f3c949f616d50f69c4fe615b2ce4966e8894d76592bcb0bed341ff) : ℤ),
    nUb := (0xcbe2c13944381400e507add55dd51d2c31 : ℤ) },
  { k := 330, b := 700, Q := 718, N := 2,
    uLo :=
      0x1000000000000000000000000000000000 * radix256 +
        0x293fffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000 * radix256 +
        0x29400000000000003,
    w0 :=
      (((0x2cfd913235ae * radix256 +
           0xb190c0da582fef8a8d363725fe640d590df92e9bedbcbca0f73c2e83bfe1ebe0) * radix256 +
         0xcd1ae8c5e427d306bb1cb2feb4a7f09e800d81e59bd120ba7b54ffdab8e6d7de) : ℤ),
    w1 :=
      (((0x474ee97d460c * radix256 +
           0x60ba3f628b8720b072c2555ca7a1093df985c1ad855d3eacd308dfd06d261290) * radix256 +
         0xe5b50916d9e56106588f6a91bd4604b0737d22dcfd9a1ec4822d4e1648c6c759) : ℤ),
    w2 :=
      (((0x6876f67a3689 * radix256 +
           0x43c0fef53a7b37b22ad81cd84c3915af1e52685027d20d2e06e9c3f30164f41) * radix256 +
         0x8dea412b27415876dca373eb62f48bb1eba272a8ee1fbf050ded8db40cf4f7a) : ℤ),
    w3 :=
      (((0x7e4de61dc175 * radix256 +
           0x7aa0f694f985b1ec1218fb18d0e6d108e8a76c34444d38731a91079d4ea9785) * radix256 +
         0xa0095a175244b4c81b1f37d77410dae9f04001b02e028aa1a8435055b36163a5) : ℤ),
    w4 :=
      (((0x2cfd913235ae * radix256 +
           0xb190c0da582fef8a8d363725fe640d590df92e9bedbcbca0f73c2e83bfe1ebe0) * radix256 +
         0xcd1ae8bdc71d09f8ef451ed7233f7e8f9c1223d2fe6f59b0b12b5ce444f25b08) : ℤ),
    q :=
      -(((0x1a51584b105d * radix256 +
            0xaf297e8833573125e58c1e36a93cfbe4eb8c931197a0820bdbccb14cad4426b0) * radix256 +
          0x189a2ab3773639fd85b6038d7b4d66766c2c5ecad29a1591c8cde3adfa790d64) : ℤ),
    nUb := (0xd0437595b81ce4e5a1b73d5160feb4e064 : ℤ) },
  { k := 331, b := 700, Q := 718, N := 2,
    uLo :=
      0x800000000000000000000000000000000 * radix256 +
        0xa57ffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000 * radix256 +
        0xa580000000000003,
    w0 :=
      (((0x3fa9cada8ac1 * radix256 +
           0x549d0a40cbba9a84f9defce4c2eba340ae0cb85f7d45a636bb357298016f334d) * radix256 +
         0xee55f681b29f1bd811c5f94aff42ad98c109edc2eced236172c7431cbdd70479) : ℤ),
    w1 :=
      (((0x64e763c98b75 * radix256 +
           0x1c2a839aa4f4722fd7cab4f254f98a1cd9b1ef4459dece47ea077669e2488c20) * radix256 +
         0x77a83db4c4bbf5c841f120f0e10ac55f62a0a1506400a92a88a6fccfbb7c40c9) : ℤ),
    w2 :=
      (((0x93d24d534217 * radix256 +
           0xb4cc837fa091afb3787265243c96d66a89863e887d0e9092e42331472f2e3c52) * radix256 +
         0xb804d827eaafda321a9dcffe9107920bd83238b17f2838325b546475cdb7f892) : ℤ),
    w3 :=
      (((0xb2b9b00d6de4 * radix256 +
           0xcbe94dd55b11b315a4d199dbf2f4c3355bf7cdec666d54f12abe6b17cc69b975) * radix256 +
         0xfc78c8146491356dd8ab93b8f3aca6283975b9c604f242090ea15ebbc7302192) : ℤ),
    w4 :=
      (((0x3fa9cada8ac1 * radix256 +
           0x549d0a40cbba9a84f9defce4c2eba340ae0cb85f7d45a636bb357298016f334d) * radix256 +
         0xee55f67bf51333519b4852dbd8c3afb5b940b64c023a69eb212174b173547440) : ℤ),
    q :=
      -(((0x253d98ef00b3 * radix256 +
            0xc78d7959d939d7aaddebb80d920de6dc2ba536e4dc9928112ed203d1e0d958d2) * radix256 +
          0x89524e91c111613c5026d503f8d20beaa096938ec8884bb093696771fbefbad3) : ℤ),
    nUb := (0xd4b8ba029bb8da5bad08e4881ff9ddf266 : ℤ) },
  { k := 332, b := 705, Q := 723, N := 2,
    uLo :=
      0x8000000000000000000000000000000000 * radix256 +
        0x52ffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000 * radix256 +
        0x53000000000000003,
    w0 :=
      (((0xda423d9e018b * radix256 +
           0x95ee42599079fc8afc4ab68cd1720c23deaef6ae1f11035d8abda6449d2a4967) * radix256 +
         0xccb737b1a7b143c46aa3e3e5150807364b5a5f892ca37364932842b49b55bc9f) : ℤ),
    w1 :=
      (((0x159ee938558aa * radix256 +
           0x9aa35aa69ee753e05a440b8ec9456943fbf90425a72674565c25d4b550662884) * radix256 +
         0x53b70c01cb9476d2c67a096a601c0c93bb8a92d601b1468e6f3b2ff656b050d6) : ℤ),
    w2 :=
      (((0x1fac7f8205c69 * radix256 +
           0x15f96857b3e7dd534afb0e54cab8faf91f017c2f7e0caffc1ba0842249f8dcde) * radix256 +
         0x854ad7421ccd5c4612d235ac88422925c87534560e25dae24fc6d57a3afc3e63) : ℤ),
    w3 :=
      (((0x264bad31a87ac * radix256 +
           0xa89a2cb2c8a436e2b1ea3897647efcbc1f8baa945e7df6be82fd973ca69d1d26) * radix256 +
         0x7b563587d245bb706342c0c6e53d45d8e1f37afa8ebdb60306b89319d5d3cc73) : ℤ),
    w4 :=
      (((0xda423d9e018b * radix256 +
           0x95ee42599079fc8afc4ab68cd1720c23deaef6ae1f11035d8abda6449d2a4967) * radix256 +
         0xccb737a7d0a5585434d63c99a26977b3fba687f649f1ef3e446be6fb2158d8fa) : ℤ),
    q :=
      -(((0x7fac55e7571f * radix256 +
            0x4b5184d0e6d57555df95501f7d35d201d4a0d77881570f8d1682e70b33bdf1c) * radix256 +
          0x86ffe0fc11920de3a50095033a997e2cbe1d797417a7007e95f7b6707d59105d) : ℤ),
    nUb := (0xe3229f4e5d6c9be5bb143fda8966668000 : ℤ) },
  { k := 333, b := 700, Q := 718, N := 2,
    uLo :=
      0x200000000000000000000000000000000 * radix256 +
        0xa67fffffffffffe,
    uHi :=
      0x200000000000000000000000000000000 * radix256 +
        0xa68000000000003,
    w0 :=
      (((0x24c49522b43 * radix256 +
           0xe794d6616deaaa8b8894eff34c5a30d02e6f5a9fb2f1ddd3d060f9c43ebef4ff) * radix256 +
         0x7c4013f855b5e6d33b8ac070ec2bb6fb147aff2cc9e3b750e9dde169c1237d64) : ℤ),
    w1 :=
      (((0x3a4697240c4 * radix256 +
           0x44dd3303fed07957009d4e37cd3902377d03e280745ce3b20e6fa26edbd7f653) * radix256 +
         0x5e5a85ca5e6641c236890395ec4ef2ec75ab7c74ac9af5c0cfbccf6adf373335) : ℤ),
    w2 :=
      (((0x555f5703402 * radix256 +
           0x785f346c229702c4fca765153419123e003d350dbc760b93136c8df3dd91d83f) * radix256 +
         0x6d35e2fa9c68f9a8b24dff8633fd7e38304aabbfc55a9f7646cae07e9c94c771) : ℤ),
    w3 :=
      (((0x673875c155d * radix256 +
           0xa972200e1b7d7e8a98fc8e17f87e57b78ed034df525a8b7dbe65e43815ddfa52) * radix256 +
         0x58d3ccc458ba85f101e6ddef7b4df9ad671a3d2df8554cc1cbc237673627b6cf) : ℤ),
    w4 :=
      (((0x24c49522b43 * radix256 +
           0xe794d6616deaaa8b8894eff34c5a30d02e6f5a9fb2f1ddd3d060f9c43ebef4ff) * radix256 +
         0x7c4013f8487307b59eb3f823a1f7b0a957c274933bad6d47e7d9b233884e6a41) : ℤ),
    q :=
      -(((0x15820201580 * radix256 +
            0x5d485ca290e5cecb78085e4480ded1674e9487e0c16b05de3e0ea8aa9d190153) * radix256 +
          0xe21a71e329bb36843b1651a4d8ab658524e3839f93818a12809be95fdbf7185c) : ℤ),
    nUb := (0xe7f7bd3e32340e2668ce5ad7155e36cfa6 : ℤ) },
  { k := 334, b := 700, Q := 718, N := 2,
    uLo :=
      0x100000000000000000000000000000000 * radix256 +
        0x29bfffffffffffe,
    uHi :=
      0x100000000000000000000000000000000 * radix256 +
        0x29c000000000003,
    w0 :=
      -(((0x5828f48d5636 * radix256 +
            0xdfa0f2a3c4918bf14ec8515502770f24803c9cdb9cb8bccd2e2a3d60fc28f836) * radix256 +
          0x8a304a4ab10a18eacf7b717775e74b6365c7f5c6705d61fe1bdf47c5a22fbd09) : ℤ),
    w1 :=
      -(((0x8bbaf2a32414 * radix256 +
            0x4fe2b0b2e87abf70fc51f982a44b9af75cca21f7e3d99b4b947eae50dfa25899) * radix256 +
          0x2bcd2420bdbaa19c5999ff3aeac18aed50172a42ad999a18ab9b73b866794454) : ℤ),
    w2 :=
      -(((0xccb37dc88087 * radix256 +
            0x1088b26d252df6e5333b7e5189e8a51f6ba9947dc74d2eca55e7014213996ebf) * radix256 +
          0x266082eeb1c5a598e7ed79e652ee83f5c61527843c9a3e124325b8ab24f9190c) : ℤ),
    w3 :=
      -(((0xf77f11547f4e * radix256 +
            0xcf68b867412644665c9351f200617ed2a6c62f6e1dfecc0c6ce74ccb06c90a16) * radix256 +
          0xa61c81851328bb777553546592607aaf9a1d4ed401122bc1f304692022ade2f9) : ℤ),
    w4 :=
      -(((0x5828f48d5636 * radix256 +
            0xdfa0f2a3c4918bf14ec8515502770f24803c9cdb9cb8bccd2e2a3d60fc28f836) * radix256 +
          0x8a304a49b2a9db8c25a5dce1a590f795ea96d363b6cc5a7b9f778b38b5fe18b7) : ℤ),
    q :=
      (((0x3391fe15cddd * radix256 +
           0x7041be0f23e9337fad89a82da1d48bd2dc8d851c4720de7e665470efe3796062) * radix256 +
         0xa19cdb1f9cb560563d2963dbb4b2276bda4cc10ea776f2d312221e861b44c032) : ℤ),
    nUb := (0xece35938e001d894bbaaa1049701585100 : ℤ) },
  { k := 335, b := 700, Q := 718, N := 2,
    uLo :=
      0x80000000000000000000000000000000 * radix256 +
        0xa77ffffffffffe,
    uHi :=
      0x80000000000000000000000000000000 * radix256 +
        0xa7800000000003,
    w0 :=
      -(((0x2f012b35fe2d * radix256 +
            0x1c8c77ff8d8ee01ada82460a2e8cc07ad4ad7b8072d3d1206c87dc6785173a1f) * radix256 +
          0x55f642d4073af9d5e830d5f98723a6a8e02f9e5378eff8dd9e8c44395068f9f0) : ℤ),
    w1 :=
      -(((0x4a801f0d977f * radix256 +
            0xa414cc61b1b8a5978bab5b3c19ee7c437f11768e8ca873441a270c56119a03c9) * radix256 +
          0x4b77de8e07736bc3f807e2f2f0096ffa62777d50d69832493469ca380549f297) : ℤ),
    w2 :=
      -(((0x6d242716b2bb * radix256 +
            0xc7686e61d03171290241c14986f17196879bf079acce1b0403215e08e0bab782) * radix256 +
          0x6e4837e15ec7f4bb0879b8b03d1514b2dad365c03b00fdccf81086c7fd75889d) : ℤ),
    w3 :=
      -(((0x83f56029ce30 * radix256 +
            0x8e51bbbdfe3033f5f3ea6598bcc4f1bdf1fd717a164699ffc5d1fc94ee18c414) * radix256 +
          0xa8d4b525f80a05079d43de9d220f0637731caa92fba4bb757faf23f7a5f899fc) : ℤ),
    w4 :=
      -(((0x2f012b35fe2d * radix256 +
            0x1c8c77ff8d8ee01ada82460a2e8cc07ad4ad7b8072d3d1206c87dc6785173a1f) * radix256 +
          0x55f642d3c36ac8712cfe0ce5c562e46cabc3c0dd22d60c46f69972bc80c56629) : ℤ),
    q :=
      (((0x1b7ef3d79952 * radix256 +
           0x878854622429c57cb1291531eb61bbc8aa63fb0e19d4a223ad9f2fee8c82c9a9) * radix256 +
         0xf5819c121f6df6d3fd2b0350856230e2f672fd6e9602ffdc7f6714d9dcc70140) : ℤ),
    nUb := (0xf1e5ca389d210c4e214730c08b35384772 : ℤ) },
  { k := 336, b := 700, Q := 718, N := 2,
    uLo :=
      0x40000000000000000000000000000000 * radix256 +
        0x29fffffffffffe,
    uHi :=
      0x40000000000000000000000000000000 * radix256 +
        0x2a000000000003,
    w0 :=
      -(((0x16dddd3283fc * radix256 +
            0x1596c498237a95f61435b9627f70d6ec0db7b0dae55c16816f710c11ce60ac79) * radix256 +
          0xb083615a1b9074ae64229e614f9b959f2f0ac885482677ddf8fe367e9e204342) : ℤ),
    w1 :=
      -(((0x243e27ae870c * radix256 +
            0xde5364ca6c081edda416a747648fbffd55f266c240efcd974576f2124217dbd7) * radix256 +
          0x72dd6e25e53403587ce4fafff7a518885fe34b20d950cce9d0015bb2701e57f6) : ℤ),
    w2 :=
      -(((0x3518405c26ca * radix256 +
            0xf6f44cff939e255bd5837880b9c17483203c7bad20f9f3491768561cfe08935a) * radix256 +
          0x7f7d56205eca34fef016e2bf3881c260d7660d4e92d97139bdf588e82ad41f01) : ℤ),
    w3 :=
      -(((0x4031dfc25ea5 * radix256 +
            0xa08315ec963d6366b5623e50e03138bd56175c6d7941da0c368b39637068dc2c) * radix256 +
          0xc9239b222a194abe8fdea8dd8cb4db9940141e376385ef7c57077ce65ad509ef) : ℤ),
    w4 :=
      -(((0x16dddd3283fc * radix256 +
            0x1596c498237a95f61435b9627f70d6ec0db7b0dae55c16816f710c11ce60ac79) * radix256 +
          0xb083615a0b11c9145dfcd906946947aa3803cb21a9e3e9494c8df75f0cff1338) : ℤ),
    q :=
      (((0xd604a7c0310 * radix256 +
           0xc8bca032488d88e78fe0ede4e51ee911483ab5e75b93b715d605e60073b72f5d) * radix256 +
         0xc25a0ce14967e31571529735fa9a73dc7ef4c61d81ea2b7ded501603503fb1bd) : ℤ),
    nUb := (0xf6ff6843e32215a080f0e209e360000000 : ℤ) },
  { k := 337, b := 700, Q := 718, N := 2,
    uLo :=
      0x20000000000000000000000000000000 * radix256 +
        0xa87fffffffffe,
    uHi :=
      0x20000000000000000000000000000000 * radix256 +
        0xa880000000003,
    w0 :=
      -(((0x144b10cc7270 * radix256 +
            0xa6c088128d1e1d4c739e2ee41945dc7d6809b9353bf81a4ee5c73363cd72d2bc) * radix256 +
          0x3604f84dbdc2066c61b14490abd1653da76c50cdfa3142bb62dc2d87f7dd676f) : ℤ),
    w1 :=
      -(((0x2029fbf442c4 * radix256 +
            0x28694ff73e00e29aa029261fd9c490c94065f43394625a338400e212ad401c3b) * radix256 +
          0xccb3788015683a1b26796dd79c7ea78ae03e8cd861aadc3e885f140b4057d8ea) : ℤ),
    w2 :=
      -(((0x2f1e919dfd18 * radix256 +
            0x146440c6eb758e7722477a8c87630dc6688b1895aac0b7f3e2169b0f62c92bb9) * radix256 +
          0x87e2c0a4540b2572161a803f3d898cbc14129f584ac63b91cc08ecf04133f124) : ℤ),
    w3 :=
      -(((0x38f8649e1d50 * radix256 +
            0x875e7b42c8514755b53fce2ab020c1e254e89598402403055dc9f996434039bf) * radix256 +
          0x5f7464f4ffdbfb48dd98723ee81fc14f4b7a34bc027d55f08846f0fd45c4571d) : ℤ),
    w4 :=
      -(((0x144b10cc7270 * radix256 +
            0xa6c088128d1e1d4c739e2ee41945dc7d6809b9353bf81a4ee5c73363cd72d2bc) * radix256 +
          0x3604f84db6704d1e0a95f1be5929e8cdf45e763340bb46da16236ac284507d86) : ℤ),
    q :=
      (((0xbdeeb27d053 * radix256 +
           0x81a8c7e4b0e2c54e2c8af73bc07eb44bd85c3afe586a3fe49e39aeaedfcd497f) * radix256 +
         0x96ae803be9271e18a4806ee5a8f699a8a19958fa30618c0b71b6db4e575c3b6a) : ℤ),
    nUb := (0xfc308c6fd98b0c903afc0c75e22e96a5ce : ℤ) },
  { k := 338, b := 705, Q := 723, N := 2,
    uLo :=
      0x200000000000000000000000000000000 * radix256 +
        0x547ffffffffffe,
    uHi :=
      0x200000000000000000000000000000000 * radix256 +
        0x54800000000003,
    w0 :=
      -(((0x4a14d3203b1a1 * radix256 +
            0x70ab0071ae8e386fe18e2e18fec978b3798d2f79f46f6e5b52631702d7deeb8f) * radix256 +
          0x2ef2c958c88f44a9157e1cfb0bd57591d6ea65559e8fbaa8094425617df3d8a9) : ℤ),
    w1 :=
      -(((0x756a89373aa16 * radix256 +
            0x1db431eced052b12e7a06333422b5225f8f262d7543a28da03d2d82ad58182db) * radix256 +
          0x56481e650f9540cdd0df49fe151bd1453aeeb12b8a5246f8c9024afc4a2213ff) : ℤ),
    w2 :=
      -(((0xac02f59557e8f * radix256 +
            0xa95e40d96c7dc628b53b30298a66bb103cc9593f6c14b7efbcb351057b4f4791) * radix256 +
          0x56b43824894190f9ddbaa8e2c0ba2a7827c5beb9414a5e830b9d67d6c7b67c23) : ℤ),
    w3 :=
      -(((0xcff8fe76989c7 * radix256 +
            0x6e6f91a2fbac7fa8db8f7cb1b4f62bf4aa212c29c79a8fa3853bf942041ac926) * radix256 +
          0xa64729e60cd562c4b7fe4c1a677a56c812f781e3c2866ba84e4ba681a0040669) : ℤ),
    w4 :=
      -(((0x4a14d3203b1a1 * radix256 +
            0x70ab0071ae8e386fe18e2e18fec978b3798d2f79f46f6e5b52631702d7deeb8f) * radix256 +
          0x2ef2c957f2ce59e08b6380ab95c11c3e6694e5c454e2340a5750b04739577aec) : ℤ),
    q :=
      (((0x2b55b616ff874 * radix256 +
           0xad09317b3e76f2a30612351a4361d9727f65335d5fcaba7eb16fc127fda2974c) * radix256 +
         0x275556248cf9d517259acbde31f4d0c5aec9e556319eb915bea15bb6c28a797c) : ℤ),
    nUb := (0x1017990e2c43c6ca4946d97a1284556ff00 : ℤ) },
  { k := 339, b := 705, Q := 723, N := 2,
    uLo :=
      0x100000000000000000000000000000000 * radix256 +
        0x152ffffffffffe,
    uHi :=
      0x100000000000000000000000000000000 * radix256 +
        0x15300000000003,
    w0 :=
      -(((0xd053a55bd199 * radix256 +
            0x73fe448d46c24e52d73a39df4b0afcbb473eb5d560d8aadb77bae516e4dbc65d) * radix256 +
          0x13712bc024466b8d89ddcb3b3def5d051f10a7914eb517bea673d81ee816ba9d) : ℤ),
    w1 :=
      -(((0x14a30a8adf5d0 * radix256 +
            0xb3bec5c0a5a9fab0b28caa9af4529a79348dd44d3da89b00ca8e0e8caa185871) * radix256 +
          0x4f1fdc4719cea85404766b54d0366571bccf73aec1669db6e53279b37ee91079) : ℤ),
    w2 :=
      -(((0x1e3b83f3dcd5a * radix256 +
            0xbb78687d0f8753660b347f1e7756a2374024254671bc5fe56973bc4af040a5b5) * radix256 +
          0xeb50cedf1ea6c35d600f70b33c75083b5a9afb12eeec080ca143f2f0387fa270) : ℤ),
    w3 :=
      -(((0x248d8dbd46205 * radix256 +
            0xca77c03fea036b7688a8b9e68287ed31df9242c1bf416b12b2257d9e00cc473c) * radix256 +
          0x47cdf871d3f8a38c6298eb3d9a190842b831b812823dc11de71028fc17665f12) : ℤ),
    w4 :=
      -(((0xd053a55bd199 * radix256 +
            0x73fe448d46c24e52d73a39df4b0afcbb473eb5d560d8aadb77bae516e4dbc65d) * radix256 +
          0x13712bc0117d96bc323b75d72549a217228c9198daa920184ff6072fff59bcc9) : ℤ),
    q :=
      (((0x79dd03522437 * radix256 +
           0x3fc081335ee7ac5ddb5270bba9479dbded4f1e77dccff02552d32975c53c9214) * radix256 +
         0x3baeb09fa9a572bfba14ec67519032bc08c90630ba6e8ab8a834bbc554b2cfff) : ℤ),
    nUb := (0x106dad0d6758d08ba93dce2f1c0db68cb9a : ℤ) },
  { k := 340, b := 705, Q := 723, N := 2,
    uLo :=
      0x80000000000000000000000000000000 * radix256 +
        0x54ffffffffffe,
    uHi :=
      0x80000000000000000000000000000000 * radix256 +
        0x5500000000003,
    w0 :=
      (((0x17e36eb031f86 * radix256 +
           0x4a24f8ce3de815cce3156d58a062097fb7c1939bae73b7e52d978293bf1e4a62) * radix256 +
         0xbdbcaae6270901e70980502f5c9b6f68b29c19f584e341197932b6a678f48ce3) : ℤ),
    w1 :=
      (((0x25dcbb224594f * radix256 +
           0xe1bb8f49a1d072661b5e7bad1b2ade4291d9f72e1b1f43302f43c35ee28476af) * radix256 +
         0xb2ddc56e82aef2f86f1951e78837ae744a650e30cde91b9760ca805dd0386da3) : ℤ),
    w2 :=
      (((0x3777982086258 * radix256 +
           0xf62d4b3ebd5902c92865d14a014958b269fde4653c04ebd65868d1cbabefa98) * radix256 +
         0x157c3f5cfb0165c7f82d176367645f77add27e4473a282f7297d095d62930a33) : ℤ),
    w3 :=
      (((0x4310306e304a7 * radix256 +
           0x5853cb2695726ffc95d2914b8503748f1445137c13a32baa0303e1203bee91b9) * radix256 +
         0x79921afc1b5084baad882e3e4a0b8bf5018f77ed95bb7d2db793e7b16d669c58) : ℤ),
    w4 :=
      (((0x17e36eb031f86 * radix256 +
           0x4a24f8ce3de815cce3156d58a062097fb7c1939bae73b7e52d978293bf1e4a62) * radix256 +
         0xbdbcaae615cda7cb9e0d4b7e9f3389d74168ca9324f4693ca0498bb5b715421c) : ℤ),
    q :=
      -(((0xdf94c72139c9 * radix256 +
            0x9796967b63e85c9938490e547ac8d4c2da1863926cab8b4b01ac40cb23662c4c) * radix256 +
          0xf5211a9f164475e6ca4edc2caa5161e29276a9a7d26494200324c29c64ca2d3c) : ℤ),
    nUb := (0x10c54a89ac4200f9e5477117efe40ad8000 : ℤ) },
  { k := 341, b := 705, Q := 723, N := 2,
    uLo :=
      0x40000000000000000000000000000000 * radix256 +
        0x154fffffffffe,
    uHi :=
      0x40000000000000000000000000000000 * radix256 +
        0x1550000000003,
    w0 :=
      -(((0x48fe5dbe00042 * radix256 +
            0x9ae5dde66e758e4909ce64e245dab75ba459b8e900f2d8c1ddfec9b000cb8e4e) * radix256 +
          0x3c6811f3a359f1b127837687b39de93688e5527ec1dd961fb887358ce4b59d90) : ℤ),
    w1 :=
      -(((0x73b1308e427d5 * radix256 +
            0x595d855e2fb320a73e0108514ece579ae646a62d39c3f7f5af0aad92e11b6158) * radix256 +
          0xaae68e94a43c9c308a49f075d89e0bba1f487e0a2dc0767a83aba38faf282524) : ℤ),
    w2 :=
      -(((0xa97c660c5501f * radix256 +
            0x331fafb4e5b5a8961ea0360fc03d27ee84b9f8927e34116168492111df8a9164) * radix256 +
          0x21ffeeb80e9dd26fa291e51d96ed41b0a9ab907ddfa607272c446c6794d9ab84) : ℤ),
    w3 :=
      -(((0xcceb431726234 * radix256 +
            0x8b10ea5830f558dc8297e5c04e8ced6b53220f1a8510eecf973f9899bda6dea5) * radix256 +
          0x555094ed523d2cafd75b1eaf93fa9c526e7950ede016151d4b7b547726edaa4e) : ℤ),
    w4 :=
      -(((0x48fe5dbe00042 * radix256 +
            0x9ae5dde66e758e4909ce64e245dab75ba459b8e900f2d8c1ddfec9b000cb8e4e) * radix256 +
          0x3c6811f38906431c8a1ef0dc5dce0e584b4767e3ce4b14ddd755cedcd8614611) : ℤ),
    q :=
      (((0x2ab2d2d042792 * radix256 +
           0xbe77a777c13d925e3432a36f08f3a03f41eced4438d11f33d10be3e2e04fd30a) * radix256 +
         0x6e7e7cc3d4ec49c4efc1f9ecfff9adda6f4c3332fb088a2cb47ef1931a064797) : ℤ),
    nUb := (0x111e775980477f62ad40c46f3f64e3014b6 : ℤ) },
  { k := 342, b := 705, Q := 723, N := 2,
    uLo :=
      0x20000000000000000000000000000000 * radix256 +
        0x557ffffffffe,
    uHi :=
      0x20000000000000000000000000000000 * radix256 +
        0x558000000003,
    w0 :=
      -(((0x5ba1ee650b785 * radix256 +
            0xed5e1c991b6e3b5daac0e4c2535fd3a3c9251936fb290fe9abca39797058461b) * radix256 +
          0xbfbb1daf408f286cef0759b381b307fdeabb64555c3fafccebc2874dc9c13b0c) : ℤ),
    w1 :=
      -(((0x913bf0fbda56e * radix256 +
            0xe9f2856321451f98062cae2696862f437f5a074da85a4c62f3168c5be37956c8) * radix256 +
          0x400ff05d055d0634a409ce86e4016b50be5f5b409f971e2c4bdd9f4cc3aef5b2) : ℤ),
    w2 :=
      -(((0xd4c3a12b7414e * radix256 +
            0x7cb687fa6a5a57a775785b75c9024563abfd8edee04aa2c05bb63aa04bdde173) * radix256 +
          0x34a04b67003b0065a4fb8200b2da68ebec7ac419387abda4ebe137791eaa71a) : ℤ),
    w3 :=
      -(((0x1013ebd1b4ea1c * radix256 +
            0xc4fe17dc4581e5140d15f7508b964a4abff6ab6599be55a0723085c78f994b45) * radix256 +
          0xc41f9fdd77e2abaa8ec3b2bca01be8613a92067d81cdabdc63725a6de2752b7b) : ℤ),
    w4 :=
      -(((0x5ba1ee650b785 * radix256 +
            0xed5e1c991b6e3b5daac0e4c2535fd3a3c9251936fb290fe9abca39797058461b) * radix256 +
          0xbfbb1daf3008d3e96b3b825f800ab3c6100e9b19525a9d01f99acb3157d048de) : ℤ),
    q :=
      (((0x359a0296cede8 * radix256 +
           0xfc9468ca05d6e43a5b6bc96443265b9fb634ee16ad313c79474c52e2732110ac) * radix256 +
         0x8054d2c3b1b40046e923289eeaa6216ea2e5a23f0ef2b2faac2904677d49b9af) : ℤ),
    nUb := (0x11793965186491bb0410f62416ec107a500 : ℤ) },
  { k := 343, b := 705, Q := 723, N := 2,
    uLo :=
      0x10000000000000000000000000000000 * radix256 +
        0x156ffffffffe,
    uHi :=
      0x10000000000000000000000000000000 * radix256 +
        0x157000000003,
    w0 :=
      (((0x7da149509b6c0 * radix256 +
           0xdd98f7df6fdd43ffab9a75507a4843681920d85427c255a995b6f476aef47920) * radix256 +
         0x79e3eb2704648d3422ef818775d75d96b05aa49226ac57555a65e1453b0a8df3) : ℤ),
    w1 :=
      (((0xc71e6ed258486 * radix256 +
           0xff2dcca39c5be8808f0f77078e175ff608b684bb9a51027b55badbf555c9d0dc) * radix256 +
         0x10d7cb2b8041084326f1fc5d3d9cee04fae130025aefbb81f0703ebbe4e7ae04) : ℤ),
    w2 :=
      (((0x123b431c606779 * radix256 +
           0x9a1399774187acd04fbec6c26b6b1661680377affe605c5a0dcc982b188f0834) * radix256 +
         0x21411965d560b32db2fbbb03f043f2c1bad8fe73c7ecb544d8cc878e7bab50fa) : ℤ),
    w3 :=
      (((0x160b02548677a1 * radix256 +
           0x9413265b0ea5d19135cb572765293e7ede0ac033cf217cc08d319c7b016b1091) * radix256 +
         0xd2877a1709f457af6f81445f00649d36839c0b486b0f8d249377531e0e936ba6) : ℤ),
    w4 :=
      (((0x7da149509b6c0 * radix256 +
           0xdd98f7df6fdd43ffab9a75507a4843681920d85427c255a995b6f476aef47920) * radix256 +
         0x79e3eb26f9109e59800a649a2d8f4c1a9fab96992a926e72ce6bb82cfb054762) : ℤ),
    q :=
      -(((0x497d2581bcdc6 * radix256 +
            0x2194d4c42c7ea480e37501b713cf1c8def95ac67728eacd1c003e77ea6d557bb) * radix256 +
          0x96f3e0138ee2ff5673904e97f7acd4dc7e2478c504134c5030efb7bbdb8d07b0) : ℤ),
    nUb := (0x11d596a68158efd60cd70c2f4097f9c9602 : ℤ) },
  { k := 344, b := 705, Q := 723, N := 2,
    uLo :=
      0x8000000000000000000000000000000 * radix256 +
        0x55ffffffffe,
    uHi :=
      0x8000000000000000000000000000000 * radix256 +
        0x56000000003,
    w0 :=
      -(((0x4c69e0df01850 * radix256 +
            0xe5102e604f353d85086b2e84d2ba82e3d2eccaf73fc0a907ceac82c07d0c5278) * radix256 +
          0xe5d0e3f46df175975092ddb8979473ab8000e607e7859b281bfd7e7fde5ca4ef) : ℤ),
    w1 :=
      -(((0x791cd7fd843e3 * radix256 +
            0x3b7dc72f5baa80b576de88aef95178d3ba72a288e9ad4e149d2b768fe81bd517) * radix256 +
          0xf17b608c8d67953b14178ab62520bffab3cf5c8f3fec1ddc3b62045c813d6ff7) : ℤ),
    w2 :=
      -(((0xb16d4669d2b90 * radix256 +
            0x85e23ccfa28ff28cfbed66ea7668262533ed81ba4475674ae6cddd4567ebaa65) * radix256 +
          0x876e506ab3e0b82d0a37ffbc4016d4f7e94ffca15186ac5498fcdddd669e7e3d) : ℤ),
    w3 :=
      -(((0xd68522b7e9cee * radix256 +
            0x66da106345ca2427b4aaa4d39b27c8c331a366e8e8ea3ef8106cb71bffb47bf3) * radix256 +
          0x8ad8ca901869a3d0c877abcf08292ece9c7ce4aac3e7e1e9ecc1871438c5b9ae) : ℤ),
    w4 :=
      -(((0x4c69e0df01850 * radix256 +
            0xe5102e604f353d85086b2e84d2ba82e3d2eccaf73fc0a907ceac82c07d0c5278) * radix256 +
          0xe5d0e3f46a7f86fdcacb99ba42f2d8e8ebd0c56f3de6d32c6974b72531cc62b6) : ℤ),
    q :=
      (((0x2cb2f71e82b92 * radix256 +
           0x566d98cf0c7543306e735a2a2696f5efe785d791a9eca50cce7ef3cf6b0f829f) * radix256 +
         0xbaa7c9cb884e6894f21c16dd6908355a55f4cf1b9fb6a4b669bebe0f213d7c6) : ℤ),
    nUb := (0x12339529c7f66cd840b3ca60380c9400000 : ℤ) },
  { k := 345, b := 705, Q := 723, N := 2,
    uLo :=
      0x4000000000000000000000000000000 * radix256 +
        0x158fffffffe,
    uHi :=
      0x4000000000000000000000000000000 * radix256 +
        0x15900000003,
    w0 :=
      (((0x42c2ef8663e84 * radix256 +
           0xb584afe89319ec0f4447625f392a2472d89a4a84e4ac21935087f405fe63837a) * radix256 +
         0x6538edbe3c831cd4d1d7fd7f7860b56b12b8352e9c35a91ad1441cbd932abb43) : ℤ),
    w1 :=
      (((0x69d07dfa2c417 * radix256 +
           0xba872a84e37a7b3cd22bb99ccc6d217dbe5643226b3b66e851f74059fc94a5cc) * radix256 +
         0x61a6fe14a4fd7bf69772faf635d9d0166289e98826178b66a8de06866cf4380) : ℤ),
    w2 :=
      (((0x9b03ec73b5eb6 * radix256 +
           0x4773689bbc7d28b5b635722690aedbf3367d12687b1539457ec80b5b16f516e1) * radix256 +
         0x31d500eeda7aec7a584f5ba1fabde6797e02f71e1ba770fcde12bb3c342225d9) : ℤ),
    w3 :=
      (((0xbb6c528280ee5 * radix256 +
           0x6580164ac0ecfa03cd96abb55bb26e59b35737c68ce21976cfe4fe1957eaaaa2) * radix256 +
         0xeb1b701677e1a5ab4add65c6a0a9c2683769168e111f8c4a040afd4f28331cab) : ℤ),
    w4 :=
      (((0x42c2ef8663e84 * radix256 +
           0xb584afe89319ec0f4447625f392a2472d89a4a84e4ac21935087f405fe63837a) * radix256 +
         0x6538edbe3b01d8cc86ec0dfccbe2f7a42e974bd9f479a5dc93f9870ec0ff9ae0) : ℤ),
    q :=
      -(((0x270d8e73c8593 * radix256 +
            0x5027a9c50608f2d8de4573d9342fd0ae5bbf89d868f4555016f4c53fe312251) * radix256 +
          0xa0e18225117e760436191fc4234c432504d366ba6b2ad195a3ca1f017ab3e216) : ℤ),
    nUb := (0x12933b0d21ab24330d7e5a6efc35005135e : ℤ) },
  { k := 346, b := 705, Q := 723, N := 2,
    uLo :=
      0x2000000000000000000000000000000 * radix256 +
        0x567ffffffe,
    uHi :=
      0x2000000000000000000000000000000 * radix256 +
        0x5680000003,
    w0 :=
      (((0x28a71bef288cb * radix256 +
           0x41ed2a8214d2ef43c22b2a6cf6ae3361b69e19337069103abbe24da2e26b2921) * radix256 +
         0xdb8aeea35a8fcb57dab34541b947e45043dc31d5a764115711d4efb3ef110a44) : ℤ),
    w1 :=
      (((0x406ee0b07c8e6 * radix256 +
           0xe787b9ebcb040d29c80a9d03572553c1abdc1abab4c4780ec01f1266650cfb8a) * radix256 +
         0x40b3906d98a3107d0780996da3f47bf3663423c0f78856f6073a17dc7282fdb2) : ℤ),
    w2 :=
      (((0x5e648f1dbfbcd * radix256 +
           0xfa7b8a1729bd1d14dfd167072e6921b6121e544b39e515ec27556c573f503455) * radix256 +
         0xcbd0629eaae82feae4a953ee4049760a87230acde0ce953f441a7474e52ed9bb) : ℤ),
    w3 :=
      (((0x722072f21d06e * radix256 +
           0xa41b8e6be90e294fdc12666c848e6e7ecdcb2ea07cc29aab2f63c52612486ee) * radix256 +
         0xaf8e00b15e639b2ac55dd6c03ee21f23d0aab69cbe601a2b4cbd39bfc94f6c26) : ℤ),
    w4 :=
      (((0x28a71bef288cb * radix256 +
           0x41ed2a8214d2ef43c22b2a6cf6ae3361b69e19337069103abbe24da2e26b2921) * radix256 +
         0xdb8aeea35a1a7ec614981f3a6ac9e7ca5bdfb73ff835e95cc6e4e3d8fb119cbc) : ℤ),
    q :=
      -(((0x17c7c4c15401b * radix256 +
            0xa59a8f69b6311de605df72966077205ff53e0187445b67d4043cc4c382a1d268) * radix256 +
          0x6528a1cadb8b0f817494b6a59f234210e59dd7877bc545f58efa67c21157fdab) : ℤ),
    nUb := (0x12f48e8115485774ddb23f200c03ccc3300 : ℤ) },
  { k := 347, b := 705, Q := 723, N := 2,
    uLo :=
      0x1000000000000000000000000000000 * radix256 +
        0x15affffffe,
    uHi :=
      0x1000000000000000000000000000000 * radix256 +
        0x15b0000003,
    w0 :=
      -(((0x78bae41351e5 * radix256 +
            0x74e71587ba9b74b175572d4e77e57ecc452dab13f603a1a53243903019247d04) * radix256 +
          0x74d5c23b377b71302f550067cce5a4ddec0f17103f007862f289208710ff1bcb) : ℤ),
    w1 :=
      -(((0xbf5a435bf298 * radix256 +
            0x96773b9cae5b604298ba4aac7fb7566eb0dfdfd7ecbcd51d20b8cd07fd53ae99) * radix256 +
          0x81512438b19edbeffc350e7b62ecf44c3c2177a22a28209f5878f1db513eb8f3) : ℤ),
    w2 :=
      -(((0x11853940ee571 * radix256 +
            0xc642a7f06d78c84bbc41fe372e2e634c9a69757f8cbbceec0a058b59ec439d7e) * radix256 +
          0xc13aae3b10cfa7ac01e4928203017f2c759e9adcdc4d6cc96ff682ca7aff0319) : ℤ),
    w3 :=
      -(((0x152ee9cc2eaaf * radix256 +
            0xc50a6933e43b9a9b04351a86d54fb9bd0b4bf91eb30e6988204f47019f217d62) * radix256 +
          0x1d6558bd87440874fb0604d3165c9b514f1e36dd47a5c7672b319f9f812df4db) : ℤ),
    w4 :=
      -(((0x78bae41351e5 * radix256 +
            0x74e71587ba9b74b175572d4e77e57ecc452dab13f603a1a53243903019247d04) * radix256 +
          0x74d5c23b37708e5cb1578c901808a5773428af52fa6929805bbcd977a2b358bd) : ℤ),
    q :=
      (((0x469f5f48a0b3 * radix256 +
           0x21902614f3bfeb9123631d5e07d1d7a26bb234c3f6b93377ee753cd7e42f3195) * radix256 +
         0xc7b61fd88cb78d36d7205291791d66492f20c0eeede87f8c24cd2c56a403a01) : ℤ),
    nUb := (0x135795c8a4062a3989e51b47db31d6f7daa : ℤ) },
  { k := 348, b := 705, Q := 723, N := 2,
    uLo :=
      0x800000000000000000000000000000 * radix256 +
        0x56ffffffe,
    uHi :=
      0x800000000000000000000000000000 * radix256 +
        0x570000003,
    w0 :=
      -(((0x8cfa98c2b8db * radix256 +
            0x6de1bc68953ff54adf7a217e163d50b910e544dd18939df4d5e7c30640d7b6ef) * radix256 +
          0xa5f09704d1b94c92c1b1ca8685a1d17b27dfd0d09091336aa1213a4b99121855) : ℤ),
    w1 :=
      -(((0xdf723e10027d * radix256 +
            0x6b7ca6bf1bb7cf2c03402c90a3f13d5e824afb9474dd4663f49cee2dd4269e48) * radix256 +
          0xba5ac0921e527c1e6e3b18ce4ba576b819a94eb62e03f86fc10cf56d2363c5de) : ℤ),
    w2 :=
      -(((0x14757c53eb7ef * radix256 +
            0xba1b2170e53a7c83ff6724f979468ea6213d3619c71c6a2769e182a242543eaa) * radix256 +
          0x192a8f9044a72dd24a9d2590163e8fe415b97303c590090d919c90c7337ceaaa) : ℤ),
    w3 :=
      -(((0x18bc71d45bc2d * radix256 +
            0x8d4d5d93ed96df1f4e1a517e51fdb98c3f046980286625d5eb6b790e7e16468) * radix256 +
          0xc60528bb95053d0f1d517d7de5860e64861517a1a85144623fa4f4ec46c70807) : ℤ),
    w4 :=
      -(((0x8cfa98c2b8db * radix256 +
            0x6de1bc68953ff54adf7a217e163d50b910e544dd18939df4d5e7c30640d7b6ef) * radix256 +
          0xa5f09704d1b2f174f512e6d59e2b12f4d9865e3bbfb9f893c00fc73c422226cf) : ℤ),
    q :=
      (((0x5277a54d49a1 * radix256 +
           0xfd9aea568677d9e123c60b128db3eca57165b6b75c49a86f1eb52b27934ee759) * radix256 +
         0x146a298d552e3772f71414d04f5991eb673b34d64565e27f067b6cd7eda376ce) : ℤ),
    nUb := (0x13bc573972c469873412d57b0bfbd008000 : ℤ) },
  { k := 349, b := 705, Q := 723, N := 2,
    uLo :=
      0x400000000000000000000000000000 * radix256 +
        0x15cfffffe,
    uHi :=
      0x400000000000000000000000000000 * radix256 +
        0x15d000003,
    w0 :=
      -(((0x575d4184f00ff * radix256 +
            0x4d2b90791b3cae58499d15ef1620e3970907f8bcd5905a7778a803f36e41c26a) * radix256 +
          0x824e065e23c0b9eb0c22bcff0b1a7bd6513d49816d77a5df5d2f94eef092e329) : ℤ),
    w1 :=
      -(((0x8a78178bb5da0 * radix256 +
            0x6bed2c5d78c57224d74144bc95eaef022f9af421ee91e78d6398674e091aad49) * radix256 +
          0xa4e25127b4833a2cdc2107c26c8a51b034bfbe31eb4c43c935c7e2d1633839be) : ℤ),
    w2 :=
      -(((0xcada841f6724e * radix256 +
            0x5654cfa2fbd6946eec8b328a497da71ed7eda168ff4530edf8011c7787931266) * radix256 +
          0x45199f02e799aa77590b7d4bc6df52c0e33bddc0d22a74e63183c807cf722e40) : ℤ),
    w3 :=
      -(((0xf5433619d0bc8 * radix256 +
            0x64c2eab4dc4ec76657b603b965e0fba80223d4d974e7f1a3d93fa253a82dd3db) * radix256 +
          0x21fe1e180942991286b3676e711c2c7d1370fd4b5bd69067e6f2d3b3d134b219) : ℤ),
    w4 :=
      -(((0x575d4184f00ff * radix256 +
            0x4d2b90791b3cae58499d15ef1620e3970907f8bcd5905a7778a803f36e41c26a) * radix256 +
          0x824e065e23a1375b714d982569f1a416129b0380862a4a58eec7e3c8a0d783d1) : ℤ),
    q :=
      (((0x331ad606c5ca1 * radix256 +
           0x1ec19be45d88c3cc8da42ecd7fca0b6b2692fb6519018d15eaf0635a9ad8eadf) * radix256 +
         0x22944ac9bb6df80e25f586cd9e13ff8409ebeb3f0beb394a0502dc6e6b0bc86a) : ℤ),
    nUb := (0x1422d93bf3888be38d0ea138bade606c8c6 : ℤ) },
  { k := 350, b := 705, Q := 723, N := 2,
    uLo :=
      0x200000000000000000000000000000 * radix256 +
        0x577ffffe,
    uHi :=
      0x200000000000000000000000000000 * radix256 +
        0x57800003,
    w0 :=
      -(((0x3aa5db52af35 * radix256 +
            0x9516b9effc9bd1b8930ac9c9770ae7fccdcc3c724cab036b68db10b45362823f) * radix256 +
          0x3e847ded78bb10e761cf963458dd505e9616e1018442ab9d4719043bce896507) : ℤ),
    w1 :=
      -(((0x5cf466606e19 * radix256 +
            0x2c02aa84a49fca66f68e035a2bec7040e93a5dcb63dd418094f7e53cca1e6d34) * radix256 +
          0x6ea982a5ce10e50d3a575bad950460ac3d422e7571ee2bfb6a217aad894d09e2) : ℤ),
    w2 :=
      -(((0x882d188365ae * radix256 +
            0xef91d4f72efc48ab8cf00b6cf19a761aa361ce24a03199e3229a0653fccb9bc) * radix256 +
          0x51696ce353430b96b0bc6f91b84dc3b4c03f0dc2ab49684260c6782a9a0e3566) : ℤ),
    w3 :=
      -(((0xa4a5397eceff * radix256 +
            0x3d33fbabf4b4327eebb4c8c9f6e8ecab943f604690ab8a24912fd98182a9b9f0) * radix256 +
          0x2d6bc6b71d58711c8aef1646ccc91c1c96c9d9a85148ef1cbedc653fd46b6e61) : ℤ),
    w4 :=
      -(((0x3aa5db52af35 * radix256 +
            0x9516b9effc9bd1b8930ac9c9770ae7fccdcc3c724cab036b68db10b45362823f) * radix256 +
          0x3e847ded78ba67ae8c7c7e03cfeea26a5dbb1a17290957c8c7df454e2efc6ad7) : ℤ),
    q :=
      (((0x224e8b0dbee3 * radix256 +
           0x96ebf094a803f8ae63833990b4e188441b6e215917323e152c1cd48876bbeaf5) * radix256 +
         0x302504b8563ba4ff8e60f4b8884bf8f8dbcf1c647bdbae9eeb1f6c7cbe8e1560) : ℤ),
    nUb := (0x148b224b8f39176d8467765c2950eaf1900 : ℤ) },
  { k := 351, b := 705, Q := 723, N := 2,
    uLo :=
      0x100000000000000000000000000000 * radix256 +
        0x15effffe,
    uHi :=
      0x100000000000000000000000000000 * radix256 +
        0x15f00003,
    w0 :=
      -(((0x25f5727663556 * radix256 +
            0xcf7d711d8ada8d63b7d5481f94b0305142c40a2402410e6f00a2c9620753f94c) * radix256 +
          0x9ee640d6c340dd9d48637d213d14493414de3c2181229143bdc3850618ea3057) : ℤ),
    w1 :=
      -(((0x3c29ca0eaa8e9 * radix256 +
            0xe6c791c55206ead026ce76177a77dcb2da281b6448ada0f08ffa1e9346bfcbf4) * radix256 +
          0x4d77f66c6f6fee29b9ac0e2f514b3dea304813dbd6971da873f64ba860c994fc) : ℤ),
    w2 :=
      -(((0x582336a65e7b3 * radix256 +
            0x7277a964cc987c6e0352614048989080ce1d88906fe508cd3497f659821981aa) * radix256 +
          0xee8af8bc6e263867a0c6aac19acd0e04ec5397cd8cb5f6d8d2f3cd17503b739a) : ℤ),
    w3 :=
      -(((0x6a9052b01407f * radix256 +
            0xefae8921deae52881e238471f0d791a5dde8e11751c500e9dc45def7d2a23762) * radix256 +
          0x83811041e5aba726bf67e4ca3f458b607513a30feeb73f39a91b68a46c800ea8) : ℤ),
    w4 :=
      -(((0x25f5727663556 * radix256 +
            0xcf7d711d8ada8d63b7d5481f94b0305142c40a2402410e6f00a2c9620753f94c) * radix256 +
          0x9ee640d6c33d71684749d1a9a3f8849b463091e90e8742f8a49e969b796137e1) : ℤ),
    q :=
      (((0x1634579847393 * radix256 +
           0x174a20a7c72c5d6c6ef92df7e5c7ac6197641140466c92818f5755313f6bd2a7) * radix256 +
         0xae91b595b0d870bd463ec49c9c08b77f9946589bc24fd9579fd4d3da3b172006) : ℤ),
    nUb := (0x14f538f6cf969b47630e7fa3147eedae992 : ℤ) },
  { k := 352, b := 705, Q := 723, N := 2,
    uLo :=
      0x80000000000000000000000000000 * radix256 +
        0x57ffffe,
    uHi :=
      0x80000000000000000000000000000 * radix256 +
        0x5800003,
    w0 :=
      -(((0x50600eba7fe30 * radix256 +
            0x34ba776fc322dd9f256765fc25b5145255b825293e49ecd1caab44f6b55215b6) * radix256 +
          0x4aa1d3bcd612724ca6a18c56d575d34add8a19edf44f0a4afb00b5d8c2d365a3) : ℤ),
    w1 :=
      -(((0x7f6447940e25d * radix256 +
            0x4ea185bf58133c33dffd4f0adc73c224634fcbe4ad14a811fbf05faa9590710) * radix256 +
          0x556cfe1d65c12cb94751f3b8f4948af0a8e25d9d392bb61fb243e4c40a2903d6) : ℤ),
    w2 :=
      -(((0xbaa020460645e * radix256 +
            0xa7876b64df3778cc3b243ff55e43d382b6df072dcc8109679043643c5080771e) * radix256 +
          0x8e7af62dcf68fdfd0fefc80e4d239ca8f31c63adc9e87dd4b06a5259d3c79a8d) : ℤ),
    w3 :=
      -(((0xe1a44be06181d * radix256 +
            0xd6b029965ebb40400bfe021fbb3b774ac9b9626bf033e4171c866abdb04d71b0) * radix256 +
          0xbd5810f5d5ef33ff754192e8cb7db61e2e02f9b9b41c33802b0c3fc6c882dc53) : ℤ),
    w4 :=
      -(((0x50600eba7fe30 * radix256 +
            0x34ba776fc322dd9f256765fc25b5145255b825293e49ecd1caab44f6b55215b6) * radix256 +
          0x4aa1d3bcd60ed2a4d77254ff55fa6f9528f32572a094715359ef914b3c178236) : ℤ),
    q :=
      (((0x2f0438d98e42c * radix256 +
           0xd02fa0ec325e562418986ef4881227cff07cd7950c875daf5513c103f406f15a) * radix256 +
         0xacb2a6094a1cca1f383a93a94a7e8d62032dd77f766461061ad718fa4a296bf) : ℤ),
    nUb := (0x156123df8972699d510e091605000000000 : ℤ) },
  { k := 353, b := 705, Q := 723, N := 2,
    uLo :=
      0x40000000000000000000000000000 * radix256 +
        0x160fffe,
    uHi :=
      0x40000000000000000000000000000 * radix256 +
        0x1610003,
    w0 :=
      -(((0x4e32f2bf55bd3 * radix256 +
            0x7464645586b8ad54e94dd374bce4365be8185baea14b5cc6a8f71ab76124930e) * radix256 +
          0x40df728db6f9eb219a0d2cd086b4fafbb8643a0cd2265d24bf62519fffcb994) : ℤ),
    w1 :=
      -(((0x7bf14841a5119 * radix256 +
            0xdb1162bf082f0e50e5624da6e6fa558935c060888c8cc8af503bf93cf7a4db71) * radix256 +
          0x5ff5757f141dda9f2dd0953c59b14cef291cb8d6ddda010a5f87f4d058d77892) : ℤ),
    w2 :=
      -(((0xb5928eeeb823f * radix256 +
            0xfa9b5c0b77a11381a293e6dd997a0f5d314bcad2a6e2b770f16c336feddee60) * radix256 +
          0x4fef8140c89b8b95fb820d714f2d4d44abf48210a0dd27063d77db7e172b4743) : ℤ),
    w3 :=
      -(((0xdb884af874a1d * radix256 +
            0xa1b4bf8b9173a0630ed9ca46437f58f1b78d908f04900b823ef79859b36fe3c7) * radix256 +
          0x704a547df601a3dc2e02bd843970b659de3bce5d2982fe711088ac14f19ac5ba) : ℤ),
    w4 :=
      -(((0x4e32f2bf55bd3 * radix256 +
            0x7464645586b8ad54e94dd374bce4365be8185baea14b5cc6a8f71ab76124930e) * radix256 +
          0x40df728db6ddb6d26980b70c75965fd44188234d26790ef819a0c551d5a9c6d) : ℤ),
    q :=
      (((0x2dbe55824f546 * radix256 +
           0x66acfe69817660fbfc147a322a161f2d4da804d9eb416be8a744de8596804863) * radix256 +
         0x5be77e563b186109fc362ccdc87a1b0b054367c9834de1dfef0e68121eeaadbf) : ℤ),
    nUb := (0x15cee9bb07233f94469f771fe48e6c7cbee : ℤ) },
  { k := 354, b := 705, Q := 723, N := 2,
    uLo :=
      0x20000000000000000000000000000 * radix256 +
        0x587ffe,
    uHi :=
      0x20000000000000000000000000000 * radix256 +
        0x588003,
    w0 :=
      -(((0x2574e31e5182b * radix256 +
            0x4e87fbac2cb460b76fc06a263d17284266161424d879e010ea84d26dea7d7251) * radix256 +
          0x1a6e519dcc7c68c07030531d9d5b0048afb4f70bc9a72bb0292614c887193c30) : ℤ),
    w1 :=
      -(((0x3b5e06cfa8a18 * radix256 +
            0xe7f80f82b0b388beae6bfceed7232c554c33206de4b6a48b9a1c7eba307335cf) * radix256 +
          0xf2fc1e7a87ba9c984aaa4d5e4030ca1921590c85fe200ae40e5e691c6395c1e3) : ℤ),
    w2 :=
      -(((0x56f8b4e0244fe * radix256 +
            0xb5f598608a6e8c4bea7fbe7c5b7069364856e41569cd2fe8d1972e25b3737eee) * radix256 +
          0xa1f0b81ad0aafe2a51020ade5da0e60dfb3e3a0eaa4b0ad205b217b642efb7db) : ℤ),
    w3 :=
      -(((0x692768dd3a831 * radix256 +
            0x9d8a796df6592b24ebfdcac31f9517708cd12f31bffc988bf98b42bc1ec8863b) * radix256 +
          0xb289b20e73ba83a291d474ca85015b1793fafd0784896c40a3f23828353115ee) : ℤ),
    w4 :=
      -(((0x2574e31e5182b * radix256 +
            0x4e87fbac2cb460b76fc06a263d17284266161424d879e010ea84d26dea7d7251) * radix256 +
          0x1a6e519dcc7bfcacc21dea15d61be82d25aaa24e6fe1d237b0a478c93efc2203) : ℤ),
    q :=
      (((0x15e923b1571ed * radix256 +
           0x997013d683ff28073eab92c89a0c0412e61d0c490c3cc47aaf97ac4c45f5c37e) * radix256 +
         0xd88dccdcbbd2aae0a46eec9aac81e7a511d5284130921c5c19ee4a01ec76d02f) : ℤ),
    nUb := (0x163e91523338086d68eecf2226bc65e4700 : ℤ) },
  { k := 355, b := 705, Q := 723, N := 2,
    uLo :=
      0x10000000000000000000000000000 * radix256 +
        0x162ffe,
    uHi :=
      0x10000000000000000000000000000 * radix256 +
        0x163003,
    w0 :=
      (((0x2d7f511edb03 * radix256 +
           0xbf8071ad2744947bccb69597d34670b2a9f2a38a40316970082e510f6f2a9ab) * radix256 +
         0xc72821b7697cbe6715e0b0d779a3e7c6542db6ac86ccc3af3b584267ee9323c6) : ℤ),
    w1 :=
      (((0x481c8f7be3f8 * radix256 +
           0x3b6702fae153710c0c83c7583461d259eedebb20ecc42a43dd2a241ad9216cf2) * radix256 +
         0x568f08890a38d68f40a8310d788762b57eec391a0e2cf008ee4eb7112c44b16c) : ℤ),
    w2 :=
      (((0x69a43b7727d2 * radix256 +
           0x5a2d16054f2dc974be14df4350bcd330e74a0c9328ac8915fb9cab2626f07616) * radix256 +
         0x238e8f248189cff8a23c1a15bcc5d576ce662fd607ed9e8370eb71c840905fa5) : ℤ),
    w3 :=
      (((0x7fba27014d0a * radix256 +
           0xe8392e97502f7cba1e327245825af0cec23f1fbe0c60ab220112406f48984eab) * radix256 +
         0x775ce9bdde1f243838a9541892bfa12c0713ef1d9331ac35b688f5325690fe5b) : ℤ),
    w4 :=
      (((0x2d7f511edb03 * radix256 +
           0xbf8071ad2744947bccb69597d34670b2a9f2a38a40316970082e510f6f2a9ab) * radix256 +
         0xc72821b7697cba4cdd74f92c01f68497ddfd7edf87a01b84ba8d2ff76b22c0a9) : ℤ),
    q :=
      -(((0x1a9d3e5d08f5 * radix256 +
            0x2f6efbe00edf27c44fb85dfeb72d6b4ec43f90e848c113acdca73f09e22ec346) * radix256 +
          0x8f66e6d1a0c1bef1e481311787bf7245fbd60c2a643a8191cab730fe4fda1799) : ℤ),
    nUb := (0x16b02181c368e929d2da5a52d1a7d6010ba : ℤ) },
  { k := 356, b := 705, Q := 723, N := 2,
    uLo :=
      0x8000000000000000000000000000 * radix256 +
        0x58ffe,
    uHi :=
      0x8000000000000000000000000000 * radix256 +
        0x59003,
    w0 :=
      (((0x3678314600136 * radix256 +
           0x5b179a92ea6ce4814a6386212d3d339cd823da48d29d539583a4569a8a929c70) * radix256 +
         0x678e22c2b052c5ec5d84d7cf61f4deab23cd68cb1eff7f6711e6f510741563e0) : ℤ),
    w1 :=
      (((0x565505ad3df85 * radix256 +
           0xaa3280a3cce5c7e9e6ce403714fc39fe68c79db76821f1f285dc1e61bb62508) * radix256 +
         0x2dc2b4a979feeedaa2c1bbb06b3e31eb77750815e1ad466acebc705ba6167bda) : ℤ),
    w2 :=
      (((0x7e79698a506a7 * radix256 +
           0x6d8291b1623827bd5bdd6c072e38966364c83bfaeac5a6227f408e8e77f9a664) * radix256 +
         0x7d220dcc4d7d16a33359e8439179f61d0dfcfac8d13e164eab64e8abe47f63fa) : ℤ),
    w3 :=
      (((0x98ea4c20e6d79 * radix256 +
           0xe8ce51814935f8cd126ebbf57c55558d325f5aaa499829e95f344bd133cf2e36) * radix256 +
         0x1b29bba4a215746924f3661402b9c0682086148914df43c7e0407826b287f7ae) : ℤ),
    w4 :=
      (((0x3678314600136 * radix256 +
           0x5b179a92ea6ce4814a6386212d3d339cd823da48d29d539583a4569a8a929c70) * radix256 +
         0x678e22c2b0529ea1c1b34f12140715fad2cc5edb9295dc642674594002f805c9) : ℤ),
    q :=
      -(((0x1fdcd4673de4e * radix256 +
            0xaf8b8d77526177fd54095de2441290030e689f92a3e4cb89a4b96b4b91238897) * radix256 +
          0xc63491e6c9e27100de60cc125cc9942ae6c1ae90689dfab702d56842219369c0) : ℤ),
    nUb := (0x1723a13a63c6c1fac9fcebb1b3acc578000 : ℤ) },
  { k := 357, b := 705, Q := 723, N := 2,
    uLo :=
      0x4000000000000000000000000000 * radix256 +
        0x164fe,
    uHi :=
      0x4000000000000000000000000000 * radix256 +
        0x16503,
    w0 :=
      -(((0x29b06b460c381 * radix256 +
            0x640202c29ef3ad2ff1ccfedfea89d1a96a93cd745791af86a8865a998399732a) * radix256 +
          0xaeb890bf862d43d0208a699ea0204458394757340f183effdaa3c80cef92e6dc) : ℤ),
    w1 :=
      -(((0x4213624ba20dc * radix256 +
            0xdd7ef7b4d39a270f66ef321326b7edd5ae292c0446085a0dcb1907dee27c6683) * radix256 +
          0x6fcfdfd5507633684f511b9a15530a88d20314c8aaaf45f8919f5af8969fb8f9) : ℤ),
    w2 :=
      -(((0x60cc96f0464b2 * radix256 +
            0xffcfbf94fc73d98708fa40672e6c766bba97fffefe11bf1fee8657539b797fcc) * radix256 +
          0x56d2247eeec6ed0f48d7fb8f8d808c4c7586fe05c03ec61ed3640f3e4307d6c1) : ℤ),
    w3 :=
      -(((0x750944a336cf4 * radix256 +
            0x60066a4c6961b6d6b3524c0d707cd23bc65193fb641fd78a84d153f10b5d5109) * radix256 +
          0xd26a7bddb08e4d9e688c3f416defb80bcfbbd210dfdd23e0f2dd8bb7d5b288b2) : ℤ),
    w4 :=
      -(((0x29b06b460c381 * radix256 +
            0x640202c29ef3ad2ff1ccfedfea89d1a96a93cd745791af86a8865a998399732a) * radix256 +
          0xaeb890bf862d34c6dd986c7b99b000dc50ccbbbc48406f2708d199ef96df453d) : ℤ),
    q :=
      (((0x1862f70595d5b * radix256 +
           0x797cf4f234a679df752233333c2e1c2c43955e8fee76aa872292ad455ee2f358) * radix256 +
         0xc1174f15ca5dc46cee080fd70b6599daad4320dac13efb5b6780cb93dfea1110) : ℤ),
    nUb := (0x17991780e22952ca605151e213165b863d6 : ℤ) },
  { k := 358, b := 705, Q := 723, N := 2,
    uLo :=
      0x2000000000000000000000000000 * radix256 +
        0x597e,
    uHi :=
      0x2000000000000000000000000000 * radix256 +
        0x5983,
    w0 :=
      (((0x135632c61a60f * radix256 +
           0x82fb0c43065b540f901a648d7221086a99c7f7629d8bd6e99af5926d58cacb1f) * radix256 +
         0x60f8545225bd76ff1c98bf325557dae7723d733bc5cc00c6905cc3080307a23d) : ℤ),
    w1 :=
      (((0x1ea5e0f49eae5 * radix256 +
           0x63c8014e56e0c587a02539833d26b00ea815d38bf612188cce3a729191b3749c) * radix256 +
         0x2b6416542632fb901262b3eecb7877d9cdce4d52d2593c2579fbcba416b43cf5) : ℤ),
    w2 :=
      (((0x2ce6012ccfdf1 * radix256 +
           0x5dee0454cc270218d6a53361f506969a95ece531971b2a3bf0877db4142a1898) * radix256 +
         0x38462d9eb55f90d5f11a93dee08f911b4c76abaaa761e798273a04a358195db1) : ℤ),
    w3 :=
      (((0x3648f6b28a2fa * radix256 +
           0xf4b73c363cde3e35d62e13e6765a034fcb6fe844effd4bd193243b322aa9125c) * radix256 +
         0xc0484d4bf6de7f1c30d2d24c4ba567233db85b92ddd2fb26e2588343e4571ab2) : ℤ),
    w4 :=
      (((0x135632c61a60f * radix256 +
           0x82fb0c43065b540f901a648d7221086a99c7f7629d8bd6e99af5926d58cacb1f) * radix256 +
         0x60f8545225bd7382688bb933e2e740bb97f25634cc69980ee8cea69b9a5b82a1) : ℤ),
    q :=
      -(((0xb4fae2e844d5 * radix256 +
            0xe0ccf50b50857178100ad4f5cb05a7a40e4ddc29588641a33344e02438e8a97c) * radix256 +
          0xca6bc202007a5cd1c68c9de974917934a341837230f0b7dc08b9db398024851f) : ℤ),
    nUb := (0x18108b6e59dc302882bd7db624ce74a2d00 : ℤ) }
]

private lemma certs_329_358_ok :
    checkFiveDBatch 329 358 certs_329_358 = true := by
  decide +kernel

/-- For $329 \le k \le 358$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_329_to_358_le_620 {k n : ℕ} (hk_lo : 329 ≤ k) (hk_hi : k ≤ 358)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 329 358 certs_329_358
    certs_329_358_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
