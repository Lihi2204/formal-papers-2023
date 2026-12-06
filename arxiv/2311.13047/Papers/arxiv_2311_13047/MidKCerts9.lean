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
# Certified 5D LLL Bounds ($n \le 620$) for $299 \le k \le 328$

Verifies 5-dimensional inhomogeneous LLL certificates for $299 \le k \le 328$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_299_328 : List FiveDCert := [
  { k := 299, b := 695, Q := 713, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000000 * radix256 +
        0x4abfffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000 * radix256 +
        0x4ac0000000000000000000000000003,
    w0 :=
      -(((0x12d28ed9281 * radix256 +
            0xbe4719b4357c0a87a89a1db682b020c977ca7da1634c0e1c4c71172f78518fb1) * radix256 +
          0x8b9f05bb5bed15cea1cd67c4c46fd46d7307efee6e769613561341771e8d9e84) : ℤ),
    w1 :=
      -(((0x1dd53bd6553 * radix256 +
            0xa49caecf9ea60641425271c2d89448d181c7317a0d738684a81cd5fcb4fe32aa) * radix256 +
          0xbfb3ee3b9d8771c14f50aa7fc2dce87e5c4183ff79a7bc82aa3e7ccf7263d14d) : ℤ),
    w2 :=
      -(((0x2bb4585efe3 * radix256 +
            0x220585ab4961893b150c543669d9666a06dca4486c593006c8634742c1cbdfd1) * radix256 +
          0xa4e25e07a31f4d5d198824ac74733e95706f97c77f3d3a7ad552134da1538746) : ℤ),
    w3 :=
      -(((0x34d7670ba58 * radix256 +
            0x2c1d3285a20900b9f746d8d51453aea3df94b01d303f8e8ec2f8be9383de5e1a) * radix256 +
          0x210f6eb6f2d1578c2d757ce36aee72cdf76bed6d831faf3b959bddbdff4488d5) : ℤ),
    w4 :=
      -(((0x12d28ed9281 * radix256 +
            0xbe4719b4357c0a87a89a1db682b020c977ca7da1634c0e1c4c71172f78518fb1) * radix256 +
          0x7077500a5707026c102d30fb6d9e2d237acb9534460be76775391d4ae6c11fb0) : ℤ),
    q :=
      (((0xb02acfd2d1 * radix256 +
           0xe655951b6929fbb999b8540c55e4280809fcb3d8aa2778685babbecd3caca318) * radix256 +
         0xac19764e998f7d821a82c00d9ab79bc93f2ab7cbe17ce6f33ba1269652d12c76) : ℤ),
    nUb := (0x63cc420a1b1aa615cd8fefeaf9c14c4cc6 : ℤ) },
  { k := 300, b := 695, Q := 713, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000000 * radix256 +
        0x12bfffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000 * radix256 +
        0x12c0000000000000000000000000003,
    w0 :=
      -(((0x6cfd7249be9 * radix256 +
            0x29c4f558142ef8c9b2b3f9648808f2121be826cf80e6c69318c64edd887005b6) * radix256 +
          0x440d0ec4b8ac51865372391c703106320a998d8075d9ba2429a5f9cbf2871e8e) : ℤ),
    w1 :=
      -(((0xacbebf0ecf0 * radix256 +
            0xea3ae849b874d8f532e075907c0d3f9f3c45f34f3538cb8054e3a0e8b6c644d9) * radix256 +
          0xf4352f792ad0258086ca39615d3bc0a4f4f7238473642da493a2ef86cd067f7e) : ℤ),
    w2 :=
      -(((0xfd112701d6b * radix256 +
            0xc87b1c3f72683f924c9062947b829f1d8810aa8a283f6987449e40bc745fb043) * radix256 +
          0x8f3b4884306145b30e398dbedd01660743781605f904026da63df88c662b23cd) : ℤ),
    w3 :=
      -(((0x131f94353486 * radix256 +
            0xa6d71faa492f14c9c39b17a3450897e494ce4e5a37fc9e08158c78ed30e5bce1) * radix256 +
          0x72a2ed27d857c8349c91a1bd72bd0ce3e6dd80687a71e42b560d4eebb18b32fe) : ℤ),
    w4 :=
      -(((0x6cfd7249be9 * radix256 +
            0x29c4f558142ef8c9b2b3f9648808f2121be826cf80e6c69318c64edd887005b5) * radix256 +
          0xf56e6b21cd96d0c0e34ac8e9ec08c3fb1cc541648029a8911bf2abb4006d0754) : ℤ),
    q :=
      (((0x3fc14cc5107 * radix256 +
           0xc075f2f1a445e02b802c7c2bf4044d8d205dcc7fb45204ed3c1d520b2e563f7f) * radix256 +
         0x1a9dbb23cacf398cf13375ac97da62fc1ee215315544382802cf6e3d5c2b0d61) : ℤ),
    nUb := (0x6628699885f6f5c8ed681e1065a6535000 : ℤ) },
  { k := 301, b := 695, Q := 713, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000000 * radix256 +
        0x4b3ffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000 * radix256 +
        0x4b4000000000000000000000000003,
    w0 :=
      -(((0x33481bb2b11 * radix256 +
            0xa287e4c2d846de0c6def63d92cf06343f1aa7e1ef36f35234796da5156ce3b50) * radix256 +
          0x17cb177ee330cdfd0fa88385ba6c2d780ac3720dee2358230753249b32c0b281) : ℤ),
    w1 :=
      -(((0x51478f27688 * radix256 +
            0x4330e9fa5667928e82f2c106e7e9cbb8cbe04c5ae46f9110fa035436bad22473) * radix256 +
          0x5dcbb573e8d12ef72a694e6e7a30a0b11d2017e72475f103507b2be89e7b46ee) : ℤ),
    w2 :=
      -(((0x771285f3d04 * radix256 +
            0xf309161d8085c7056a3ef067a4376fbf1dc26550883514d6bd2e5245953f2fca) * radix256 +
          0xd98484ed67ac7e1022553eec1b824e0d40b4acee85d314d33e9385e0dc1ca29e) : ℤ),
    w3 :=
      -(((0x8ff74258483 * radix256 +
            0x95d4a6d3e78f4b417dad7d1483777e15d2f3a22f460dd9eeeecb296a3bbb3631) * radix256 +
          0x728344d3a651320b7bd057852afeaeddce7429add819d1e8b785e8ed1c3bfa22) : ℤ),
    w4 :=
      -(((0x33481bb2b11 * radix256 +
            0xa287e4c2d846de0c6def63d92cf06343f1aa7e1ef36f35234796da5156ce3b50) * radix256 +
          0x54c20ac8585efb492d526e1347532071eecf9691720808132dcbb4987dd7d7f) : ℤ),
    q :=
      (((0x1dff7374b76 * radix256 +
           0xa0a905377e20b48215035d2dbaf96874da35ce3bf1005bedb26c79e56403e938) * radix256 +
         0xda2093624cf90ae111578ada5fe9cc4c373ebb7eb9a3805828a2e694ca2316c2) : ℤ),
    nUb := (0x6890c58d3019d42d0b0c4d2ea930644691 : ℤ) },
  { k := 302, b := 695, Q := 713, N := 2,
    uLo :=
      0x800000000000000000000000000000000000000 * radix256 +
        0x12dffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000 * radix256 +
        0x12e000000000000000000000000003,
    w0 :=
      (((0x3f4185fc01d * radix256 +
           0x4ce6ed61d0ad5558892525673360ca8a06454b4af3174c2d8bf172d6aedc179b) * radix256 +
         0x19d5f5feba7719f1594cd67e7a27599910ea731e8881d0d885a14c26a0c55f72) : ℤ),
    w1 :=
      (((0x64422097275 * radix256 +
           0x3b8234690bb2331127f8e3b310a0ed19fe71e117a9136835dc3b10768f33616d) * radix256 +
         0x6fb50367988f35e8aaee5c4444db9185da5622311bd92a000a65f8399c46a8fd) : ℤ),
    w2 :=
      (((0x92e03266f15 * radix256 +
           0xb26628bbbda5eac071093359214527479b5608f84d2d334f72feece245b754c1) * radix256 +
         0x87535fbfce576d61aefd27dabe40a874bf212504cd53c6df3c0b60a751a91116) : ℤ),
    w3 :=
      (((0xb194f7b1cb6 * radix256 +
           0x91dd5d8e258fba0da52279f1e132a2d9da8cce7c1ba3c6bc023500837d0fdbf6) * radix256 +
         0x4d28ed5e220b5bbbfc91d513c193f263dd30163ed5914d83cdb2827c0f6055e4) : ℤ),
    w4 :=
      (((0x3f4185fc01d * radix256 +
           0x4ce6ed61d0ad5558892525673360ca8a06454b4af3174c2d8bf172d6aedc179b) * radix256 +
         0xe6dabe31f444ef1b8cc6baf7e4250279e8bb7275f1e3e6b54b30b20ef734507) : ℤ),
    q :=
      -(((0x25009a9b257 * radix256 +
            0xee9b47073b04ddb89ed3be4bdd40228ff82c95ccb5fc1c0850499d9fe05749df) * radix256 +
          0xb04877b989e2668787f3e20ffc799b0e54fb0b64b0e5c04dcba973bce1f23621) : ℤ),
    nUb := (0x6b058a53f067aace5d75ffc04e76194e20 : ℤ) },
  { k := 303, b := 695, Q := 713, N := 2,
    uLo :=
      0x400000000000000000000000000000000000000 * radix256 +
        0x4bbfffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000 * radix256 +
        0x4bc00000000000000000000000003,
    w0 :=
      -(((0x42c9cdc1e23 * radix256 +
            0x3bcb7d6b1c82ea28a3a61d80f08ca3121b98a1ada08d63d5330d37e483b49537) * radix256 +
          0xeef07b7b00e2123188995256877fab0b1790e6925eb02137bb14441c19cc48d5) : ℤ),
    w1 :=
      -(((0x69db60b5abc * radix256 +
            0xdd65228acd6bb60a1ba9aa79fc6bd4dabb878efd80056c1e3382cdb0de563d51) * radix256 +
          0xda396aca7d2204c3d017776ca4d3b3146903f4f328015fe91e2dda81626a89a1) : ℤ),
    w2 :=
      -(((0x9b13def0f1f * radix256 +
            0x3bd7da8997445bd908ffce4e4535e833da11e42a5ea9e2eb8b35970332c8599f) * radix256 +
          0xd61ab9297cda2d7357f71e97ac7a50b79f2a99fd89ebcf415f81e09d188ee5be) : ℤ),
    w3 :=
      -(((0xbb7f9a7dfd9 * radix256 +
            0x275ccd9c404e6bd9741f47d1c6b27091cf099a0c03b2cf31e555ef83465904d8) * radix256 +
          0x860ae0c89dcfc5ec5f2dea296cfb3cdb4ca61410e43b75cfcb0f80a30e46bf25) : ℤ),
    w4 :=
      -(((0x42c9cdc1e23 * radix256 +
            0x3bcb7d6b1c82ea28a3a61d80f08ca3121b98a1ada08d63d5330d37e483b49537) * radix256 +
          0xe8eaccd0579ed86f8a7c8c8255310789bff8f6d7ac2607b44082ff16f3596a96) : ℤ),
    q :=
      (((0x271192f3c99 * radix256 +
           0xa199a51fb0e8cbe178038cf90bdf31c89feeed4fdf780849007595cc5aa1a820) * radix256 +
         0xfdf56914f289c8696549284e885abb47873a9cfbcf8335c7570ca671c631f175) : ℤ),
    nUb := (0x6d86ed0c2454e5b2c3d58d4eef03b68f13 : ℤ) },
  { k := 304, b := 695, Q := 713, N := 2,
    uLo :=
      0x200000000000000000000000000000000000000 * radix256 +
        0x12ffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000 * radix256 +
        0x13000000000000000000000000003,
    w0 :=
      (((0x197414a74ef * radix256 +
           0x77fe28767edaddf6f499f8a7923b45d0416a0780982dc19c6a43b6ea569a6b0d) * radix256 +
         0xbf5b64dd2cb1474da7d690b469fa1e871aa4947f92e93cd8541130aa86e5a711) : ℤ),
    w1 :=
      (((0x2857be57bb6 * radix256 +
           0x482fc6664d6ae38a173ceac672cb4542c99f008c3a47fed80602db7dcef33e11) * radix256 +
         0xd55dfcc6ed8467dd527d4ff8632b85c35762c4c9a8ae9185a8362a74fe9fe2b8) : ℤ),
    w2 :=
      (((0x3b19deec658 * radix256 +
           0x709d039e3772a9917e4af1a64dede8ad2757b4bc8f04ae3ddb4d87fda08bb1e0) * radix256 +
         0x51f3e56ecc04f2bac307329795a03d3c0203800a8c196135a253a7fc4ab698f9) : ℤ),
    w3 :=
      (((0x4774f37f76c * radix256 +
           0x751bf53aace5da40f083141c625f8c1837c79f5642062edc95d1335d97da915b) * radix256 +
         0xe47e8e1b040a2cff6e02481d016726b7f955f41d7da0c717a9360f1614280ba5) : ℤ),
    w4 :=
      (((0x197414a74ef * radix256 +
           0x77fe28767edaddf6f499f8a7923b45d0416a0780982dc19c6a43b6ea569a6b0d) * radix256 +
         0xbe359f202f5b629cc9609159f9b5c788e820497c0b915a91a12d786af0d400d2) : ℤ),
    q :=
      -(((0xee3a9b06c6 * radix256 +
            0xd0319defce90059322a2f21ee08fff728834f90ba21a3d3b9bbf24937858d305) * radix256 +
          0x702ff04847b4f2507a5d5180ef0e94c7194d401d3cffa35221271762f931228f) : ℤ),
    nUb := (0x7015238a7b7a22e91c0dfd6b43f4000000 : ℤ) },
  { k := 305, b := 700, Q := 718, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000000 * radix256 +
        0x987fffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000 * radix256 +
        0x98800000000000000000000000003,
    w0 :=
      -(((0x18d75ba495ca * radix256 +
            0x69a1fecb566f6cbe3f691b73b5b38f033f83e4df2ea5b9b132c064690569c487) * radix256 +
          0x91c63443472925420e48466cc064bd33a4f5c4e8c77ae5c0a435d89b19c54e2) : ℤ),
    w1 :=
      -(((0x275f580b9c1b * radix256 +
            0xa7d27372d076507f302fac72efda775bc410197882c9611d3bf5eba02dfb0783) * radix256 +
          0x3edfaf05fcd050db3ccb844a400d438cc82d4d4ccd026209d7baed79d579b0f5) : ℤ),
    w2 :=
      -(((0x39adf8d2563d * radix256 +
            0x368c437b1c4116bce1cc6e3a1705f69cafacb82ef8e785c2603ac6ca5968bed) * radix256 +
          0x23fec9d3fd61abbe39f22ed288aca7d58fa3dd9a405e5201a1f3e0ef844ab982) : ℤ),
    w3 :=
      -(((0x45bcf994ca68 * radix256 +
            0x22bfe19cbaa40167e8ee55540376f2fb380e89024f2b131ab26058920c7517a) * radix256 +
          0xc540243d10259a39514430e67d9bf1d382e1fa22babe0a6719a574155336ab10) : ℤ),
    w4 :=
      -(((0x18d75ba495ca * radix256 +
            0x69a1fecb566f6cbe3f691b73b5b38f033f83e4df2ea5b9b132c064690569c487) * radix256 +
          0x26bbf4ce31ee65c4fd7aef962a7c611703d3e76038264707dcb668fd6b5153) : ℤ),
    q :=
      (((0xe87fc670651 * radix256 +
           0x3e3074a77a06e3c0f0c690ff3a26e858848c34995423a76c0935873728914306) * radix256 +
         0xcd87c5a15774e4566e638629cbe83aab48808af93ba7972f4ed527efd87ae67a) : ℤ),
    nUb := (0x77fb472f2ae4f7736d7101449361286b87 : ℤ) },
  { k := 306, b := 695, Q := 713, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000 * radix256 +
        0x131ffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000 * radix256 +
        0x1320000000000000000000000003,
    w0 :=
      -(((0x157766db31 * radix256 +
            0xd45782a9d36307ba8cc58015eacf56aa2bd737e1c485b8e04384bdd698783fa8) * radix256 +
          0x174870142721bfeccb55ff07849760b7df85cfe39a6acd95ea978118bfd8c1a1) : ℤ),
    w1 :=
      -(((0x22060178e7 * radix256 +
            0x60869940be6c339fd2b9e96b7ed77fe962b0a5fa416324441eafab29ebfd707f) * radix256 +
          0x463ca72d453c7e9faf7ac1d3afe74ffbee11020798bfe939f2b82d876e809940) : ℤ),
    w2 :=
      -(((0x31d7ed83b0 * radix256 +
            0x3e2a118455fcda4f2d6c983559e0c230dbe35efa35a2905fdefec130c935b32d) * radix256 +
          0x590d195908c18721875925716bfd955fcde1fd40acfe9c0990e674cea5b65606) : ℤ),
    w3 :=
      -(((0x3c438b11e4 * radix256 +
            0xd394e3d06aa8054f7d65581eec5ed9e115ccd442610a5d77ccd17835b30c1f2d) * radix256 +
          0x2a89a35710db16f0f4057e58740ac388100b8d4f638591ca2d8abd7245a833c0) : ℤ),
    w4 :=
      -(((0x157766db31 * radix256 +
            0xd45782a9d36307ba8cc58015eacf56aa2bd737e1c485b8e04384bdd698783fa8) * radix256 +
          0x1744910e1bac44c5336cf035db3e4f8b0ad9ef6316af1aca14568d34260d3bb9) : ℤ),
    q :=
      (((0xc8e9a9db5 * radix256 +
           0x8c2f1696eb092be545f469559408293f36d96e187cdd6b63db2aed53538530d7) * radix256 +
         0x338bc3ef6075d4aa164356d4b74bf971a9172a9596a5876e832ca543c7bdae7c) : ℤ),
    nUb := (0x7ac330d3ab890cfab714cc500d12baaa14 : ℤ) },
  { k := 307, b := 695, Q := 713, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000 * radix256 +
        0x4cbfffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000 * radix256 +
        0x4cc000000000000000000000003,
    w0 :=
      (((0x22400c9a6d * radix256 +
           0xc69274a691cf7ef7b8bf06df1b34ea889149fbac72f0682e8f827b7b761f729a) * radix256 +
         0xe1b492444fd255936fa4284565ee162e1214eb2a24a6cda167e7eb4d5c8e8157) : ℤ),
    w1 :=
      (((0x3649077c06 * radix256 +
           0xb9783413a84bf2fc9234f7870068b1161b270cbc2a3dc515d97f5ede2953886b) * radix256 +
         0x38ab7e9209dd7687e51c4a493bf58f95cb031b4ad5f6922a741e196fbe182a9a) : ℤ),
    w2 :=
      (((0x4f86c7a419 * radix256 +
           0xe791114a7e4bc8331dd9369ca9d0cb462d56e98e4006559792fc51dfad2277af) * radix256 +
         0xd5b47ea6be44f709003741527438508c060fddf2cec73e7619f3a8b62debe714) : ℤ),
    w3 :=
      (((0x602706b2da * radix256 +
           0xc7d5fe01a017d8bd5d3d31c203a8599d891e3fbf56f776bbc7fcaa354b08445e) * radix256 +
         0xac6098acd321965f052ed99a9e15a11794d7c9dab4e28f1d718b96d37a2489ce) : ℤ),
    w4 :=
      (((0x22400c9a6d * radix256 +
           0xc69274a691cf7ef7b8bf06df1b34ea889149fbac72f0682e8f827b7b761f729a) * radix256 +
         0xe1b17baa5f9d37a4fabc832f377f9e2130ab0efd0d417236a025be385a397263) : ℤ),
    q :=
      -(((0x1408fae198 * radix256 +
            0xf2e5bf6d167c7404d975f0a7e533c68d89dd110fb74d5ce749fce362b33415d0) * radix256 +
          0x5aa3d22c43ecc013967befbf182a58bbfcea387533efe59d72a27fcdd2c41fa6) : ℤ),
    nUb := (0x7d99333e55ef2ce37d4ce5d33b698ffff2 : ℤ) },
  { k := 308, b := 700, Q := 718, N := 2,
    uLo :=
      0x400000000000000000000000000000000000000 * radix256 +
        0x267ffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000 * radix256 +
        0x2680000000000000000000000003,
    w0 :=
      (((0xef84e219f52 * radix256 +
           0xcdc1981b575ce306c16f39fdf5054fc0fb1b2ef98b61c5acb88bd7c5fc203569) * radix256 +
         0xa124a7d5d5e2e58f1186defbf60fd48634e8b23addac3289203df1693c9fcfa0) : ℤ),
    w1 :=
      (((0x17ba0f5e6638 * radix256 +
           0x4d63074446aef749b047645caf92b328a6236509ff7bd43cb2ba03f38fa0764b) * radix256 +
         0xf4c8152e844eebee9d2b98e7ee136317691bdef90b860ee20d1635696c1be85c) : ℤ),
    w2 :=
      (((0x22c2564d0ecb * radix256 +
           0x40b84bf9e09549ae22b844ae268a66e171fb99f7a4495d95c759e1c769687773) * radix256 +
         0xda1cb99cb51da7b33b77ad60a5e93b5493acb4c10b363af7eeb5d91a565aa8d1) : ℤ),
    w3 :=
      (((0x2a06a40fe55d * radix256 +
           0x191124a9459bf9e61a12f2b8bb32cd1ae956fc4379cce24416d3ed7901cc975e) * radix256 +
         0x97311d79a3247d507a2a32c5449523b5e5b54b1bd418fda587ad8900532b2b1b) : ℤ),
    w4 :=
      (((0xef84e219f52 * radix256 +
           0xcdc1981b575ce306c16f39fdf5054fc0fb1b2ef98b61c5acb88bd7c5fc203569) * radix256 +
         0xa077e10dbac2e227fd8d0cc9929c91d33715e48f73c547d2ac463035af0c61df) : ℤ),
    q :=
      -(((0x8c1c13cc6e5 * radix256 +
            0x7fa16f28ef521442eed82a5eba8d6367ab083610741a0e8ffa2e2c2d938040e3) * radix256 +
          0x21ef70f111a56bc865995ec0b6a2dcf39ae6bf144b3c1c32b9aa9de38fd97a2e) : ℤ),
    nUb := (0x807d89c99159905f52de751d99973ca200 : ℤ) },
  { k := 309, b := 700, Q := 718, N := 2,
    uLo :=
      0x200000000000000000000000000000000000000 * radix256 +
        0x9a7fffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000 * radix256 +
        0x9a8000000000000000000000003,
    w0 :=
      (((0x41628a4973f9 * radix256 +
           0x20d3602d233b691f643e8deb8f447a105da8df11e07d4aa8c649fb16e7dc7e91) * radix256 +
         0x298b10b1d7f5f6a0be7849dcd45aee7297c3603ce70ad9324ab8a5165a9decab) : ℤ),
    w1 :=
      (((0x67a1f560bcde * radix256 +
           0xc4827f9a90e9d86a21b35d20a0c697d72c9e1a1898f786c98f33abba9267ab28) * radix256 +
         0xb9d27c1291eb3df1fefed55d71596f9576967e913cbbd750ddfedecaf3894487) : ℤ),
    w2 :=
      (((0x97d1afccd13e * radix256 +
           0xb96cb3020a3c26eb0f61239664820b34c0870508ad5670290e61cd7603d89fef) * radix256 +
         0x99cb7f3c3e70a423b71ca3a160947c2d6281d9124b471c5e6587bbb2d67fdc3a) : ℤ),
    w3 :=
      (((0xb78f05ee93e8 * radix256 +
           0xbe49e81c3c275be725003aae25fc1eef7c7123a7e97506bdbdd9c71499b4f018) * radix256 +
         0xdb5cfdb11f105b1aaf8e19989d1c3de3d2f7f8d0bf5b038986581109528c1432) : ℤ),
    w4 :=
      (((0x41628a4973f9 * radix256 +
           0x20d3602d233b691f643e8deb8f447a105da8df11e07d4aa8c649fb16e7dc7e91) * radix256 +
         0x2811be4250c3813447841a08601e2f50786fa6e0229541264e869cc691c0c361) : ℤ),
    q :=
      -(((0x263f6b1748e5 * radix256 +
            0xa3af1f6d6dae6f4abd74cf3511821dc6cef53b06b87a3c20c8e9b0a3aa8b2c99) * radix256 +
          0x544780faae674695150a8201306e22031073d575028f21cf59e02e9d372f7881) : ℤ),
    nUb := (0x83707097094ad36e33fbb6a8e5b3fbab57 : ℤ) },
  { k := 310, b := 700, Q := 718, N := 2,
    uLo :=
      0x100000000000000000000000000000000000000 * radix256 +
        0x26bfffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000 * radix256 +
        0x26c000000000000000000000003,
    w0 :=
      (((0x50157371293 * radix256 +
           0x611155b2d043fcebc247afa7a5232b6e18f5fc41bda38c72c78ffd576a23d8dd) * radix256 +
         0xa2023fb2ac4c38f4f8b82d61e000b731cda2fa31cf00cbef7dcbe816461bcb24) : ℤ),
    w1 :=
      (((0x7eee07ecec5 * radix256 +
           0x9c880f74d472da9d49436490a75de7738df2044846b27c2d0b9724a3bea59d22) * radix256 +
         0xa817f7795420ae0643ab475aeb286c7461bc7e50c819c27926c56438e8e42e56) : ℤ),
    w2 :=
      (((0xb9f2e51a89d * radix256 +
           0x6d43bc6fbc4c9563fce7d87f85310cded9f360b4025aee30328c392bf3f20965) * radix256 +
         0x80919e8b418da54698e55beb92e2eb63faa1e0f896c041481019990c52df588f) : ℤ),
    w3 :=
      (((0xe0d2d9668ca * radix256 +
           0x831d6726b78cedf81d44850f237e56bc71025385fe1e9723a5100976fbd7f82a) * radix256 +
         0xd7a23c2914a1f109b1d53d3d1d119386a07decf09874db17bbf67a835e72e675) : ℤ),
    w4 :=
      (((0x50157371293 * radix256 +
           0x611155b2d043fcebc247afa7a5232b6e18f5fc41bda38c72c78ffd576a23d8dd) * radix256 +
         0xa1f3ce87bdd41175570f7afd47c059c84b3591421fa768aa5e3e188abdb14401) : ℤ),
    q :=
      -(((0x2ed8947bc32 * radix256 +
            0x3b76b9c2042eddb186fbb4e9023abc0574fc0806890eefba4407274c5481c445) * radix256 +
          0x17710f09eb9142ca9406d4deb082a3bafeeca18360dbef473fbd4029957a2198) : ℤ),
    nUb := (0x86722491a1a2e427b1228c4e8c83f6ae9c : ℤ) },
  { k := 311, b := 700, Q := 718, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000 * radix256 +
        0x9b7ffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000 * radix256 +
        0x9b800000000000000000000003,
    w0 :=
      -(((0x60b0f9ce8c6f * radix256 +
            0xbc3c476833bb414a5391d2aa06e9a46a8c6c465b1b50684c6e5d39e16f68171d) * radix256 +
          0x43a9ef435511e769364bfcdd786ccb8dab5ab900c235a01b3a92378a00415f94) : ℤ),
    w1 :=
      -(((0x994089d6fefb * radix256 +
            0x3df11ca141852ed9b430c6beed26b2395757a42f8c84b7dbf0500c5a9f8b8608) * radix256 +
          0x37ed549d263dcfabccb230bf930b2fbf5f31439abb784abb0f7fb22cc142a887) : ℤ),
    w2 :=
      -(((0xe082a145176c * radix256 +
            0xd2572e98a088bdd34d2968f0470b0ef9dbfc3405fcf4bb818204bbef7c53569d) * radix256 +
          0x1f761d7cd2275ae49cd97a10171f0f419689201b2e3ea54294239abf5989265e) : ℤ),
    w3 :=
      -(((0x10f726372c492 * radix256 +
            0x23b541c7336983c0a9182df711e577145d16a02b1a480e6b629651f85d5a8e38) * radix256 +
          0x471e2ede41d0d3d0f4382b8bb8e1a6ddfb02ad499ab295aa3c24ebebacc57d2b) : ℤ),
    w4 :=
      -(((0x60b0f9ce8c6f * radix256 +
            0xbc3c476833bb414a5391d2aa06e9a46a8c6c465b1b50684c6e5d39e16f68171d) * radix256 +
          0x431e70447f904dc42229cef41921ae510edc9b8ea8be0cef80c391209e5a2b96) : ℤ),
    q :=
      (((0x388f9008728b * radix256 +
           0x81b4d5390dc9ed8f609ef414e63d0dcecaeb5dd471344f8f81f2d27930236eeb) * radix256 +
         0x9c752f473f6f294cdcf18f4455da4f4663e60b82036f72addd6ccb0821c5f934) : ℤ),
    nUb := (0x8982e36f6dfe0114494bc7a421c6ec856c : ℤ) },
  { k := 312, b := 700, Q := 718, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000 * radix256 +
        0x26fffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000 * radix256 +
        0x27000000000000000000000003,
    w0 :=
      (((0x48244b8a0b78 * radix256 +
           0x138528cd79a94907ac6cf9036d5c9c4187f823d523427bd5d77eab70b5746bca) * radix256 +
         0x8c0f59015d50756b51df10a64fae69c6ce936645c574df030deca0fe163685e3) : ℤ),
    w1 :=
      (((0x72578e1e1266 * radix256 +
           0x7276ab4260873c7884efce642f60d9d25164f63f8e14bec8dbeab23f80459b45) * radix256 +
         0x4c5fe594ed477cd49e2eb1357c63a1dfb0764128bf7259b64e77388ecfb8e23e) : ℤ),
    w2 :=
      (((0xa7820d9e7e0f * radix256 +
           0xef4c6c77c30fff0393b920e73a1f500adf7bf47b805588c5e0fd9b0e2c338805) * radix256 +
         0x29af1265b80ac56089530e7d938af0f40ad768fa0c1544b59612fc33780b6c62) : ℤ),
    w3 :=
      (((0xca870f1ff278 * radix256 +
           0xa2df9f6c5184169d2f6cf578b133298c9ea2461c7b38a20ae7008d12fa61f12) * radix256 +
         0xe95d461a4870df4af165e7636c987efb806ba6befd6c7e3d08808601f3ca5e51) : ℤ),
    w4 :=
      (((0x48244b8a0b78 * radix256 +
           0x138528cd79a94907ac6cf9036d5c9c4187f823d523427bd5d77eab70b5746bca) * radix256 +
         0x8bdb4ef24be95ecb8d5c090348bc8d0610f2cfbefa4ea6872409d4d703f4c02a) : ℤ),
    q :=
      -(((0x2a33429406ee * radix256 +
            0x5ef18274e6ddf370d882d560c2043d90c96cd26a6ad242f3046c06cecad12f7a) * radix256 +
          0xff436222f254baac0179dd6de89b3fe8edce454561392341d5e2357e79bc8879) : ℤ),
    nUb := (0x8ca2ebb3ac587bd5575003e11979bb0000 : ℤ) },
  { k := 313, b := 700, Q := 718, N := 2,
    uLo :=
      0x20000000000000000000000000000000000000 * radix256 +
        0x9c7fffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000 * radix256 +
        0x9c80000000000000000000003,
    w0 :=
      (((0x3ce0d4a33b11 * radix256 +
           0x8f8e0a464403eb4423d22a1ecdd2465ae7f6c62a919ecceb157a51516badb615) * radix256 +
         0xb0729da7ea6ef6db13bfd81fc45195d2beec978596ee98899856443d9de9c737) : ℤ),
    w1 :=
      (((0x607d5f42566a * radix256 +
           0x764da17926c833551f013ae1646a60777b926bbc658ed3d2a3d8469cd4fd0efc) * radix256 +
         0x87326a67bb4e4e426c45f37879e3177578b7e73b98930155b8746d568f7776ef) : ℤ),
    w2 :=
      (((0x8d5adb26caa4 * radix256 +
           0x586f45c1130c6f804a0ec6a096c51e91ca152f9c2c3b17aad76a69797a1ee6b6) * radix256 +
         0xe124c8fc568fda2906d57614c99ad4f98168df05f111f4b2f9f3b437183ce4ed) : ℤ),
    w3 :=
      (((0xaae826a3e69f * radix256 +
           0xf08f86897a1fd1311f25b204ce746485f32820ec750990ea5a513f5f8de3f079) * radix256 +
         0x8d672027741143da13d8143215b380c97a59b8aef0042b9f36fa402c31b35cca) : ℤ),
    w4 :=
      (((0x3ce0d4a33b11 * radix256 +
           0x8f8e0a464403eb4423d22a1ecdd2465ae7f6c62a919ecceb157a51516badb615) * radix256 +
         0xb05ca89dd05814d958b0a6820eac0e2ef4912a879a292e371fb18fe123d763f9) : ℤ),
    q :=
      -(((0x239c8a9f1b58 * radix256 +
            0xe6bf9732e2c44810fb2f10c296981a1c939ba591d3f006e78e5df54b694f58e6) * radix256 +
          0xf1652a5779f99c2baef651667a721c66f61393ef6be16f8bdd53b3fd1533744b) : ℤ),
    nUb := (0x8fd27cb0c2f9f559f666e4aff6714f177c : ℤ) },
  { k := 314, b := 700, Q := 718, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000 * radix256 +
        0x273fffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000 * radix256 +
        0x2740000000000000000000003,
    w0 :=
      -(((0x2f3d6218427b * radix256 +
            0xc2a1bcb9e32ed4fda0ce6d5fd3dc4e0bfe7dbab8b9ff26c4adbe0c3e720e9197) * radix256 +
          0xcf4e249b768eb20e9a145a76445ce3a4686682e21fef52b2e6c0f7d85c1e9c0a) : ℤ),
    w1 :=
      -(((0x4adf8f10e279 * radix256 +
            0xbb67d50c6eb1c1637c1516454de11768334fbd2b96cad662f5e3ed2941ba2bf8) * radix256 +
          0x2ac1146b128bb310d7da5486d697a3b5ed593e2b70e54140129406a4026fb1c6) : ℤ),
    w2 :=
      -(((0x6daff7572f5f * radix256 +
            0x8fab73e7e2c583bae0712a7f6d1b0ad1dbd9c32f8699cfc86e625c46b670e0e3) * radix256 +
          0x9ce36f1fdcca9816018c8ec89a04f0c84c8af0fc142e0b3117a528ffee640c37) : ℤ),
    w3 :=
      -(((0x849e6b369f18 * radix256 +
            0xec82741d219fbccde6bffd5d37ea079ec9ef21a286b946cea210c715888f1e4e) * radix256 +
          0xd28909628568bc4f80ec9b36470909528e9714290e2033ace93292cb1d3cd36b) : ℤ),
    w4 :=
      -(((0x2f3d6218427b * radix256 +
            0xc2a1bcb9e32ed4fda0ce6d5fd3dc4e0bfe7dbab8b9ff26c4adbe0c3e720e9197) * radix256 +
          0xcf459fb96ab7dd163bbb69bde86411f59ff513ec0b04f6c10b4c506c633fd3cf) : ℤ),
    q :=
      (((0x1ba22cf89ffd * radix256 +
           0xf8c618528b82ec65db46a8e57a04c95c34d20272dccbaf9e4825e0eacfab9a60) * radix256 +
         0x65d20c5805de48b7c5630a83357cb1db8c617ce0c79d34000382e2944d8adae6) : ℤ),
    nUb := (0x9311d68a41aac8df41a58f4d22b67f4504 : ℤ) },
  { k := 315, b := 700, Q := 718, N := 2,
    uLo :=
      0x8000000000000000000000000000000000000 * radix256 +
        0x9d7ffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000 * radix256 +
        0x9d8000000000000000000003,
    w0 :=
      (((0x62ce7ff23bcb * radix256 +
           0x8500e821e94bc07bd159b9f6a421b7cdb16cdcb6aca5ecb2ec0ba97bb942c474) * radix256 +
         0x8738b2f8e860075771e2f30ad0925e89853379396bb2b9f030163322db6f81) : ℤ),
    w1 :=
      (((0x9c9ad5698872 * radix256 +
           0x2d7a225c869cc2d7d14a1820894453fcc0d00a735eff82d4d7b1a6a595feaa1f) * radix256 +
         0x405b11667bcf57afd26261019561a98415b0373a45bb9b745e0eff651cfbe682) : ℤ),
    w2 :=
      (((0xe56c027c3fb2 * radix256 +
           0x9ccd88fd319978766a09e63b1df27b217afe19dd65ade0616c9cc7b3f3a180d4) * radix256 +
         0x6f4e96db2d53b713a0a641f53cccff30457ec5d2e5576f1ef80eb80f47d7dbf5) : ℤ),
    w3 :=
      (((0x11562a373d62a * radix256 +
           0x1649881da32145104edc91a03d0b366cfc03603e7f47d810e956608a7f6578c1) * radix256 +
         0x403f84d406b92e9333ba8cde67dd94bcd64db685cf2b49d735a3eabf61b19008) : ℤ),
    w4 :=
      (((0x62ce7ff23bcb * radix256 +
           0x8500e821e94bc07bd159b9f6a421b7cdb16cdcb6aca5ecb2ec0ba97bb942c474) * radix256 +
         0x7e4feefb5461ef1ecffa17c67a4e4cf7f6e7baba8b10994db883f476354703) : ℤ),
    q :=
      -(((0x39cc55774ca6 * radix256 +
            0xa8793a3a9d51025bfff05e29e5229c2f0f632dbcb2599621eba5fd29dcbbe5ab) * radix256 +
          0x4ab578133851f93da6058f31569839effd4b866aad55ec96313e31be2d10963a) : ℤ),
    nUb := (0x96613a36e6365afa52613355a60a53a00d : ℤ) },
  { k := 316, b := 700, Q := 718, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000 * radix256 +
        0x277ffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000 * radix256 +
        0x278000000000000000000003,
    w0 :=
      -(((0x31eb9dc925e6 * radix256 +
            0x631d690872553e3e26a4d184d17f1b5ca76b52e1321446d42f3c7c9ca7baf78c) * radix256 +
          0xeb2c351ee070b4c7c4c235e465aecae4e1cc49819e5e3108a0f6015f4bb2c26f) : ℤ),
    w1 :=
      -(((0x4f1f3672cc6a * radix256 +
            0x505732a6415f97b9f5c275d7b10c5dca1763d441df98e867cdbdd7d93fe95002) * radix256 +
          0x93063cee0b548161fa38736eb42b80c5c18d4f6c2403ce95470519f936ce8f5b) : ℤ),
    w2 :=
      -(((0x73e959a9bb9a * radix256 +
            0x379428247dc29a7a30a049308efe252f3a4ba9de47e282750ab33ee453980fc9) * radix256 +
          0x28a782901cb18e7107feca6dd92ea4c93cc2de2dbb797df34e17635fa7478376) : ℤ),
    w3 :=
      -(((0x8c24eb3aa607 * radix256 +
            0xa8a6f8936b158334a9a0f2d20dbdf126ef9e8d25c23b0672cfe00c165e6b1967) * radix256 +
          0xb486ba3129db8dff3d0d390c79782e7ecc44520046fea5d7b52712c210b0f5f6) : ℤ),
    w4 :=
      -(((0x31eb9dc925e6 * radix256 +
            0x631d690872553e3e26a4d184d17f1b5ca76b52e1321446d42f3c7c9ca7baf78c) * radix256 +
          0xeb29f4f629e526cc14d0cb960d2e757cd932fb4ed4dd24d574bbede94882a9c6) : ℤ),
    q :=
      (((0x1d3398a9a683 * radix256 +
           0xed39c99dcf0a597bcf1da452df8d426d6ff88160ad84a1939e815b3c982e5875) * radix256 +
         0xaa9bf9b17fe16ea6c8ecd388be655b0368ed2b7a156e3aea81379b87d30a03fe) : ℤ),
    nUb := (0x99c0e982a43d01ea615a78a7eefa3f6600 : ℤ) },
  { k := 317, b := 700, Q := 718, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000 * radix256 +
        0x9e7fffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000 * radix256 +
        0x9e800000000000000000003,
    w0 :=
      -(((0x130d2394d43d * radix256 +
            0x569d71307c11b2c68c975dfb0ce7381c1a0e7f5fe73a153ff5f43530a8ba7460) * radix256 +
          0x8492e34a565f7bd712d77b50e380430d6b6671dc22431ece9a7a6d728653303d) : ℤ),
    w1 :=
      -(((0x1e321518c9ac * radix256 +
            0x1aaffff20ce655689b7dcb9cc2adecebc38a9aae0f20cedb46957b20b2fb18a8) * radix256 +
          0x82af962992dc17c2a8414135db10564b156f34ed560f5bc8f191a1ad9b8b4054) : ℤ),
    w2 :=
      -(((0x2c3c5db4fc17 * radix256 +
            0x9523fc2566de9ef4be684a7d51274518fae49cd4efe38a69d26f1614cadfdc7a) * radix256 +
          0x3ceec7ad80a97126d691e1f26263bf166154ae1ee652a3d431c71b5b6e8ea165) : ℤ),
    w3 :=
      -(((0x357bdc32adc4 * radix256 +
            0xab70b55ca51e7e1f093d95993f1b4ed9897552bbc31da33a14f6ea60b39fb9d2) * radix256 +
          0xba9e4f3f514467d426885811a70af7bf6239974e28f774e14d8e76e6e537878f) : ℤ),
    w4 :=
      -(((0x130d2394d43d * radix256 +
            0x569d71307c11b2c68c975dfb0ce7381c1a0e7f5fe73a153ff5f43530a8ba7460) * radix256 +
          0x8492755970c1d78ad5e13f8b81179919fc6ab4852b665647eec95bbbbc7ec09c) : ℤ),
    q :=
      (((0xb24f183f56e * radix256 +
           0xc4128ec190d4a2a20ee66da1b5c6b4cfa97c1b4e27e6b99b50a145f00a40a447) * radix256 +
         0xfea3d5a423968ef684133dd898364e7614cc28a0a32d6282b6124f932a569b52) : ℤ),
    nUb := (0x9d312710b0583c716e96a7b8e2ebcf8daa : ℤ) },
  { k := 318, b := 700, Q := 718, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000 * radix256 +
        0x27bfffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000 * radix256 +
        0x27c00000000000000000003,
    w0 :=
      -(((0x8dc79047ac3 * radix256 +
            0xc629420c915e27f4cc704386728ac4508418c7570f06a578fa1830159eadfea8) * radix256 +
          0x7b886e4bee4cc8bb38ee3a84b321c9db7fd235f36643facbfec45e801cee9bf9) : ℤ),
    w1 :=
      -(((0xe0b71b73fac * radix256 +
            0xc971748e027f6800392c15a47a05e6ca40bdc13090c47fa1d8c6ac87b336e7f9) * radix256 +
          0x4997f76ea97309071aebf36216f9510341d9aa0c3ce20042c1bf9d1b26a1f15) : ℤ),
    w2 :=
      -(((0x14933b057058 * radix256 +
            0x5ca72e2ff6c6d0e37644ba440a7323fc830f55d77b9cf4ae152bcfe3f06a6666) * radix256 +
          0x283d4c0f127419425ff9fc0abcce846098b346b2ec6e6bd4efd385a7a2e5c964) : ℤ),
    w3 :=
      -(((0x18e068773530 * radix256 +
            0xa0a14adb4079018a3520afcb0e7b12d4770db9ffc5ebf84c3a5aa152c130c863) * radix256 +
          0x43aec7e6a3700696c16cdf24ceb0a79b5e6bc9ba3e37d5d9e0d2177fbd08aa0a) : ℤ),
    w4 :=
      -(((0x8dc79047ac3 * radix256 +
            0xc629420c915e27f4cc704386728ac4508418c7570f06a578fa1830159eadfea8) * radix256 +
          0x7b8854ba808d7a54609f6c76d83740a11cce439a9140a7bd41a8b5ab3e08979b) : ℤ),
    q :=
      (((0x52ef8b2c4e9 * radix256 +
           0x34832817121400b6cbbd21e077b2279bca4f9d981bdda28deae7c721488e950) * radix256 +
         0x89309828a52f69fb4741ee71b42bac3376d3e436b14e3a64b1c81f2319c6e5af) : ℤ),
    nUb := (0xa0b2365d8e93ec71d3cb61bf698752088c : ℤ) },
  { k := 319, b := 700, Q := 718, N := 2,
    uLo :=
      0x800000000000000000000000000000000000 * radix256 +
        0x9f7ffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000 * radix256 +
        0x9f80000000000000000003,
    w0 :=
      -(((0x35ba80c8eb5a * radix256 +
            0x8b8e01f3921156df32c5d6e3138947c0e8fc095421a23b8da2a5d6ff65846853) * radix256 +
          0xb26f2922a87b945003a49e9bd72387de8625323910a2564043f2edbdb006bc3f) : ℤ),
    w1 :=
      -(((0x55285f1f8f7c * radix256 +
            0xb9f76dfaa44a4c6719bbb77f2088f90ac09d52036bf41b05d8c74efc8f33485e) * radix256 +
          0xecc620cac95d887fb6ad48ffaf3bc50e49352314456f05aa6dda60c904c376db) : ℤ),
    w2 :=
      -(((0x7cc0f793d7ef * radix256 +
            0xdd374bed0f987f20c6542cfe91d6977a06f5d26cf8489eabc82b97dbf3c245b1) * radix256 +
          0x63c74672d1036f6b7d92f571979c0e9b3e5602dfcf320a86c821730cfa393a60) : ℤ),
    w3 :=
      -(((0x96d5c59a123d * radix256 +
            0x63c482c57e478fffb56ad97383f6aa7a2cca98ad3c335b533f61d232ec4c6dc8) * radix256 +
          0x4eb0d991f2685e5b41f6fa898dc6cdde6695bc6f20fd5a7e4bb446747528e10) : ℤ),
    w4 :=
      -(((0x35ba80c8eb5a * radix256 +
            0x8b8e01f3921156df32c5d6e3138947c0e8fc095421a23b8da2a5d6ff65846853) * radix256 +
          0xb26edb9f1ad2636350cff6b0cb1151be16ee7fc0ca39702a33c51fac92970c96) : ℤ),
    q :=
      (((0x1f6dde56a422 * radix256 +
           0x2e696c071238f587e6f5e09c0cffb149d7a148af4a51df78362177fd29aee00b) * radix256 +
         0x3ab6d9b806d5ce4f936b0b237149dbf954b8b44cf7e3f6b4d7e5aee1be3959a9) : ℤ),
    nUb := (0xa4445bc1243f4a8f2541be18a7e8f95489 : ℤ) },
  { k := 320, b := 700, Q := 718, N := 2,
    uLo :=
      0x400000000000000000000000000000000000 * radix256 +
        0x27fffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000 * radix256 +
        0x2800000000000000000003,
    w0 :=
      (((0x8d0bd92cdb62 * radix256 +
           0x9a725de0176a2b59962bc23be08266476b116b46ca4c6f19c38f1bfbb4f2226f) * radix256 +
         0xbbb00efbcac7d0955cd4276ca46c1eb79a6363d1c9748f28b9ac4b6a6cf962fd) : ℤ),
    w1 :=
      (((0xdf8d95e9ff2a * radix256 +
           0x421f59970bb3683296dc94ad25b6ef5cc9ba3974af93e2522a1dd975158a3d01) * radix256 +
         0xc83c276295ce4557fe4f4316e23347f91be9334ca3c3d3e6b90966dd7434386b) : ℤ),
    w2 :=
      (((0x1477fd3d79461 * radix256 +
           0x2d4b57a0f6d019165bc815f1736f060ce12b2cf79a5fed0ac6f62e8c4a79f3e1) * radix256 +
         0x27a3c4189bfbfff8c5947db7e49b016111f13486cf53e4977964626d1ebaa38f) : ℤ),
    w3 :=
      (((0x18bf78bb7340a * radix256 +
           0xfbd79f765c95f0554d6bd625e46ceb72fbc2b68ba17d470e714567a1b0325d3b) * radix256 +
         0xc350289c32e498f7b9aa57d987cc5f734a023f8efe60514939f00e0ce2a8aebf) : ℤ),
    w4 :=
      (((0x8d0bd92cdb62 * radix256 +
           0x9a725de0176a2b59962bc23be08266476b116b46ca4c6f19c38f1bfbb4f2226f) * radix256 +
         0xbbafa93d7c38d66c3cd95983953382706540fd7a8347b52685dd7b2a12264b17) : ℤ),
    q :=
      -(((0x5281bcbd23c7 * radix256 +
            0xa7acfbb6f4493cd900b0d271453489155ea8ce2de5477338668ebd7960981a92) * radix256 +
          0xd0a58e246718b1ffb089e8821066af31b357871994c75799e5430a3bb2c27d5) : ℤ),
    nUb := (0xa7e7dc70cd184810c515a2472000000000 : ℤ) },
  { k := 321, b := 700, Q := 718, N := 2,
    uLo :=
      0x200000000000000000000000000000000000 * radix256 +
        0xa07fffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000 * radix256 +
        0xa08000000000000000003,
    w0 :=
      -(((0x24cdf0839d38 * radix256 +
            0x3077178f27f8009e6a2f86d0e7d1ac0ee19890a8f5dc986f1497adf07d73cf4e) * radix256 +
          0x835dd7d588316120499fe8ae10c5e59fa359305a78af4cf51758b90804a6a3db) : ℤ),
    w1 :=
      -(((0x3a556bb9daec * radix256 +
            0x7c8e1df1a46a2ed68ead457747d696b100d0a88fbebed2076a40befbd0021d1a) * radix256 +
          0x46e25ee2d52c3aa22d5a14b1f49cc7071802d99021d5c62519847613f80c64ae) : ℤ),
    w2 :=
      -(((0x557510e8d284 * radix256 +
            0x5d82f2e4a7aadb8c1abc4a7e2151e54bf81659a4d6071e5f7779fb1b4486064f) * radix256 +
          0xd2a1a63da803b077bc5494b3ff90b5eae1cc15e435dd989af54262a20bbf44f6) : ℤ),
    w3 :=
      -(((0x6752ba6ed89a * radix256 +
            0xe61ce85c2ed28766f48489689b85286f4c87dea717bae85718059546097e2751) * radix256 +
          0xc9c9eb66a01755eb13ab6b23413ed0405a7906cd1696f5e3bae04b7f3cd10fa8) : ℤ),
    w4 :=
      -(((0x24cdf0839d38 * radix256 +
            0x3077178f27f8009e6a2f86d0e7d1ac0ee19890a8f5dc986f1497adf07d73cf4e) * radix256 +
          0x835dca8f492084993d9ef8454bc16014c5c1ddf924226f44c71cfab346055fed) : ℤ),
    q :=
      (((0x15877b363db4 * radix256 +
           0x4c1706627c722e38247dbea66004eaa21f3817e6c8e2399855a9110b528e4dcb) * radix256 +
         0xc3950d29234d5c477f90191922cd1cedf506dfb2e87fc353e1df53de9423a516) : ℤ),
    nUb := (0xab9cfe8173d414448cb629eee8834fc2d4 : ℤ) },
  { k := 322, b := 700, Q := 718, N := 2,
    uLo :=
      0x100000000000000000000000000000000000 * radix256 +
        0x283fffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000 * radix256 +
        0x284000000000000000003,
    w0 :=
      -(((0x9f9e39967e7 * radix256 +
            0x7c74f01fae1d2a2e1ca65d23efc8b213801b446fc088b74eba8350cab1a62016) * radix256 +
          0x4b55642733d910b4ba186217f4f842f111f3062b7c9379363301a37d9d864236) : ℤ),
    w1 :=
      -(((0xfcfd1820800 * radix256 +
            0xc58ca7587def537c30f5b56a25afb53196b2dd91f4a7ee50774922af1bf40f23) * radix256 +
          0x122a2ec77476ebdc41cdb910c6bdbb72b1fe4fd25e3971072e298f5616c46c3c) : ℤ),
    w2 :=
      -(((0x1729f25ec4f8 * radix256 +
            0x67878cbf6d51fd0a1ed07720f47e6a39242935c6fdb81c6c0aa4036c95358348) * radix256 +
          0x4ea7dc7602a1b2b37a69d9f9858091d1705452868a605d4316b43f1e37cfff6f) : ℤ),
    w3 :=
      -(((0x1c01ac4b2625 * radix256 +
            0x1a4ff61628916c2d944ee56047aa56ff3d10bf1089f6ff3490bbc33967e93305) * radix256 +
          0xb721de77ffa8e610bbf257f2d048ccefe587b05de30486d291e7ada5db05b007) : ℤ),
    w4 :=
      -(((0x9f9e39967e7 * radix256 +
            0x7c74f01fae1d2a2e1ca65d23efc8b213801b446fc088b74eba8350cab1a62016) * radix256 +
          0x4b55625aa463aa0d3f042b7a96c06915e9fdb3a8253c69be0523edcf96b68755) : ℤ),
    q :=
      (((0x5d5ede8a019 * radix256 +
           0x4917b738cfd2294e144f584635e7031e16979922341f3701bcc5d1e46a4def0c) * radix256 +
         0xc6d709ba0e370a498d483424cd832c7fdab5fcfd9c06f38cebabc8d1a54d2fa6) : ℤ),
    nUb := (0xaf6408e9ae077a9ff08bf43131e32fce74 : ℤ) },
  { k := 323, b := 700, Q := 718, N := 2,
    uLo :=
      0x80000000000000000000000000000000000 * radix256 +
        0xa17ffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000 * radix256 +
        0xa1800000000000000003,
    w0 :=
      (((0x361d52a3119 * radix256 +
           0xe9bc3fa5e16342d118b5576ba405f98aae3eadf512c06fa3843b15fb1ab28c9e) * radix256 +
         0x542cf97e988e6e56f338b0b7906c6e122ae6dc4ce8b59c3136a3d2d91d7701b2) : ℤ),
    w1 :=
      (((0x55c4ff45315 * radix256 +
           0x532af116b6f5c17f33a551888a44362a139bcddc751a960f304df3914b7f762d) * radix256 +
         0xf26bd560a55a8ec0c8ec29cb7640fbc06a44e66900b429b873ade09f5a16e8ae) : ℤ),
    w2 :=
      (((0x7da66b5f03d * radix256 +
           0xcfc957a23b2ab6175693f261f5eeacdbf07b6ccf309b8a3ac1a1eb51b3e13688) * radix256 +
         0xba371f3a6102542a9bd1e68244d35a7051620d598f4b8893d1aa1315e511e9bf) : ℤ),
    w3 :=
      (((0x97eb31a6ce0 * radix256 +
           0xb1e56ebc8db987a9d8f282c89b5a5c4de1f4ec22d7696240eee8a200708c01e6) * radix256 +
         0x764d161a3a59d1d098d07597cbde968727d1bd1e7f8ddccf088ec755b4a02351) : ℤ),
    w4 :=
      (((0x361d52a3119 * radix256 +
           0xe9bc3fa5e16342d118b5576ba405f98aae3eadf512c06fa3843b15fb1ab28c9e) * radix256 +
         0x542cf930866faf2ca0fd54f679c254868eb7d90ec8d9174936c8ed3efcc57dae) : ℤ),
    q :=
      -(((0x1fa7aca21fb * radix256 +
            0x696eb170d5927eae1aeffa1ce63e3c9f655d1fe7625a266bac12dd9630cce98f) * radix256 +
          0x9e3f3dacbf4f94c22c0dbcf0f43b37e3e2416f42ab8d0821b93afcd5dafb43ff) : ℤ),
    nUb := (0xb33d4383db71cede01aa2bc94c9f7df753 : ℤ) },
  { k := 324, b := 700, Q := 718, N := 2,
    uLo :=
      0x40000000000000000000000000000000000 * radix256 +
        0x287ffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000 * radix256 +
        0x28800000000000000003,
    w0 :=
      (((0x39bb884398f0 * radix256 +
           0x8ec9bd944482d221e949ce2735a10facc35889a79c81e972c15a25bcf0771769) * radix256 +
         0x9457146b87f8d01a49f2e4223e8dbcde532a499ad90596ba2f3625270d97613f) : ℤ),
    w1 :=
      (((0x5b810123430a * radix256 +
           0xbad9d02cb8c72c9f998d02be16da2439c51917914e78b231d05fb47c94f5ddf2) * radix256 +
         0x47a7458de14c2d491fc5cf7809389333e29c59f59b3a6450edbbed8923306bba) : ℤ),
    w2 :=
      (((0x860d02e0349c * radix256 +
           0x43fc23f7d03772ca600ee8f4ecbe7b2b84b48380e85fe5642d81478423770a83) * radix256 +
         0xda523dea439dbef51ccc4b8d4e892d1d682dd2f1826bf05aa5ada60796150e76) : ℤ),
    w3 :=
      (((0xa2136487ba79 * radix256 +
           0xbffedb46407b1a8fe750a561a3e987a0fdc0b2a42e55e619413903cd35202570) * radix256 +
         0x1a403f9e14102f926c298876f8fe7c7055028e53a3b57239c2097976d239f491) : ℤ),
    w4 :=
      (((0x39bb884398f0 * radix256 +
           0x8ec9bd944482d221e949ce2735a10facc35889a79c81e972c15a25bcf0771769) * radix256 +
         0x945711d1351bc629ef69fd0bd21fa152eec4b163087b19ce5e81380ada8af2ea) : ℤ),
    q :=
      -(((0x21c578dfaa1a * radix256 +
            0x2c10129874445a7db0433496e139148d01c08de9b1f6c8bf0f058ebfa47ec688) * radix256 +
          0xb353766077bada3097d7f32d5e5a1d260b19a9272037c48f51dbb6d0e4e25749) : ℤ),
    nUb := (0xb728f71048ad1c58b16f1f4d6569f65a00 : ℤ) },
  { k := 325, b := 700, Q := 718, N := 2,
    uLo :=
      0x20000000000000000000000000000000000 * radix256 +
        0xa27fffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000 * radix256 +
        0xa280000000000000003,
    w0 :=
      (((0xf3fe8ac2409 * radix256 +
           0xa51a6190efdfb0447d6a803172af6ea880166e7baa04452dbade98ec5f6f35c1) * radix256 +
         0x2f2d2678f22f6766b5d2c2eea19ca522bcc7fadeb57113f04c8e5564fb6f5830) : ℤ),
    w1 :=
      (((0x182b8c96c7fb * radix256 +
           0x40d0e3662134232640a4e053c8485ed3e6741e4377f87540b7c18a3f354496f) * radix256 +
         0x9e1a86efe9341751171fa198008feb4a630b5899e438ef55955eb335cff978cd) : ℤ),
    w2 :=
      (((0x2368987fd593 * radix256 +
           0xb7aa8accf24db3a7522a7b89a4ecc63201199f56beb8e0321ab021236ffa0608) * radix256 +
         0x65e3133ed12925e9612f24ad483509c32d70a80ff5498a04a54209695678b3f7) : ℤ),
    w3 :=
      (((0x2acfa8659749 * radix256 +
           0x53e3a47fa5883a276daf5ab1577d70a9b782267d3db0e8d004772e159a2a85af) * radix256 +
         0x9980495c1b5d583d0945689914f22906714a43d241247691898111fce465e550) : ℤ),
    w4 :=
      (((0xf3fe8ac2409 * radix256 +
           0xa51a6190efdfb0447d6a803172af6ea880166e7baa04452dbade98ec5f6f35c1) * radix256 +
         0x2f2d2620f195d3fa3c459740111754a6419a8aaaa390bcd137770839b49ac158) : ℤ),
    q :=
      -(((0x8eba3eaa3f1 * radix256 +
            0x5ef2aca5723391ede69fcdd3c9d51744be50d3688d7b4226509d7fb793e513ae) * radix256 +
          0x6eedcf6263412b4e409142af86fb630d923374b1b6e0553d33844c5cc5d2eb88) : ℤ),
    nUb := (0xbb276d3755464ddbbaf93ef52b7c0d1e30 : ℤ) },
  { k := 326, b := 700, Q := 718, N := 2,
    uLo :=
      0x10000000000000000000000000000000000 * radix256 +
        0x28bfffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000 * radix256 +
        0x28c0000000000000003,
    w0 :=
      -(((0x59778a6f3390 * radix256 +
            0x79c9aadb94fad640c9a7393ea4872fb0160bcbeb53dbcf7bbc04e365d59f8f2) * radix256 +
          0xa7f43dd77760e77d7bcf73abbe4352244902ce454d02ff5dd19064511fee2adc) : ℤ),
    w1 :=
      -(((0x8dcd40d427a9 * radix256 +
            0xd41e25b1f81f5d4db2e345af74746336f0ae948b50b877b39e3a77433631f41f) * radix256 +
          0xcede163e01f5ec401aa2629651ae7f96b2dd7d4614c8ad4743c5207ea3f4e6a1) : ℤ),
    w2 :=
      -(((0xcfbc5ff05d31 * radix256 +
            0x4752c4de95416bd054fbc053b57b864397b52ffde969569002594b839f1f95aa) * radix256 +
          0xd6131091a560fd6b746d4e0107a713301063a158f0ffc746f77ba511741fd2ec) : ℤ),
    w3 :=
      -(((0xfb2a5e2d9751 * radix256 +
            0xec24c63688e2b2071057128480ec22945758e0dab46f04333b6d5b92cecfef88) * radix256 +
          0xb4574662dee19c5a770c2aed367fc339c88c1ee8c538583864539377235a652a) : ℤ),
    w4 :=
      -(((0x59778a6f3390 * radix256 +
            0x79c9aadb94fad640c9a7393ea4872fb0160bcbeb53dbcf7bbc04e365d59f8f2) * radix256 +
          0xa7f43cd551baac0cec41bb12eea1db0f81365456b0d8387a14d355188c805ae1) : ℤ),
    q :=
      (((0x3455b664f419 * radix256 +
           0xcc818b043ecfafe9a648d21b8a2bf03bef4dd7cc9b7ababbe27a290cd8d7fb2d) * radix256 +
         0x26eb1ec8246b80bd73abfd73c13abc0db0b62daee485ce831292500a94880573) : ℤ),
    nUb := (0xbf38f08b9d40032f965555489587ddf9fc : ℤ) },
  { k := 327, b := 700, Q := 718, N := 2,
    uLo :=
      0x8000000000000000000000000000000000 * radix256 +
        0xa37ffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000 * radix256 +
        0xa38000000000000003,
    w0 :=
      (((0x1e3dac7d6e9d * radix256 +
           0xb94f224d1644876c8e9349cac93eeabb0787dde778f8068857b6b753b33d4da3) * radix256 +
         0x86f78575ca8041ddeaa05c37d3ac66b150c65ab9e7bcd8bb386ec7b67a1dfcd9) : ℤ),
    w1 :=
      (((0x2fee433ceb12 * radix256 +
           0x715160093882485e23d5b28dc22f792dbdd4f65d21a5af4328bd9deb874e2470) * radix256 +
         0x3e742ea08053f2c852fc972eca9740bad97eaa64ba46194d7b744c1e9ad0e0db) : ℤ),
    w2 :=
      (((0x46379c20923a * radix256 +
           0xcaa5f0885d5c32d7df18d786ce5965261302ae5a4578cecc16d3f6df64157ef1) * radix256 +
         0x32cab86b5d7a88a030ecfd03d66575a21026f3274281a469924ccb786338b3df) : ℤ),
    w3 :=
      (((0x54e5a0429b87 * radix256 +
           0x42a7424064a18343e1439822e0599fd23afd80eeec94d1452eb11080b3cb70dc) * radix256 +
         0x9a8537e30189043bf1e761683b44ed4d988feece673bd4c85af264a3027a0b87) : ℤ),
    w4 :=
      (((0x1e3dac7d6e9d * radix256 +
           0xb94f224d1644876c8e9349cac93eeabb0787dde778f8068857b6b753b33d4da3) * radix256 +
         0x86f7854a29a06a454bef6712e75f60d817fc147b7627d414ee72b4f7b497dc4b) : ℤ),
    q :=
      -(((0x11b096bf7c74 * radix256 +
            0xb8023dbc223dc0f1954268c2f8f08e72b64d1875a8ada8bad106e697d410d6cc) * radix256 +
          0xb77ce07f670b1dce54c8767550999a30e3eabadc343126216cb54a594ccd82c3) : ℤ),
    nUb := (0xc35dcc8c2602c99ad94ad018f9abb517a1 : ℤ) },
  { k := 328, b := 700, Q := 718, N := 2,
    uLo :=
      0x4000000000000000000000000000000000 * radix256 +
        0x28fffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000 * radix256 +
        0x290000000000000003,
    w0 :=
      -(((0x49a4057e4e82 * radix256 +
            0xe7977924815f8f26e27eecd8fee3f6bdfd4623f93194a78dd8ec6b70b18ae08d) * radix256 +
          0x97e1b9a8e040d9747b48108c74382d6939364cc5f5a9a2ca23588eb32fcc915f) : ℤ),
    w1 :=
      -(((0x74b7bf404775 * radix256 +
            0x8f2bf34b411963697aa3aafb4513a302af6e99df0f7ddfdff5bb22b52b875c5f) * radix256 +
          0x676f64a07bf757e5ecdc09f99bd9d5a6fa9a5803b0a79075dca789bc3ad02302) : ℤ),
    w2 :=
      -(((0xaafd09cc0fff * radix256 +
            0xf87e280793f36b9c127c615745127a042efc73f93de2866da371e92b31a6d07f) * radix256 +
          0xeaa6039f45c68a49fda2d5dcf76e85c140c76959119f8e6faeda9a5020e37e23) : ℤ),
    w3 :=
      -(((0xcebc50b31163 * radix256 +
            0x1b0ee4d3704f4ee8471a62af51dc73d276e924106f599faaa1a68dc21ed05c1f) * radix256 +
          0x157ddb4c98ea988cc4e9d03ba075292cd1125ca39bff596a4b5010224f61a8f3) : ℤ),
    w4 :=
      -(((0x49a4057e4e82 * radix256 +
            0xe7977924815f8f26e27eecd8fee3f6bdfd4623f93194a78dd8ec6b70b18ae08d) * radix256 +
          0x97e1b973c164f653263c657b1f280a5a7f4022cf6bb3fb9f90a26fdb25b17172) : ℤ),
    q :=
      (((0x2b13b9c1f8f2 * radix256 +
           0xa7947a26bfb9d4429824be22462fac44b22875e5dde938521cceb74479fc7bd1) * radix256 +
         0xcf8dee8b32c5c4834cc143245dd396a452e0c289e67eeb7f06fd8d333b852ecd) : ℤ),
    nUb := (0xc7964da68ebd6c9869aaef26accfb50000 : ℤ) }
]

private lemma certs_299_328_ok :
    checkFiveDBatch 299 328 certs_299_328 = true := by
  decide +kernel

/-- For $299 \le k \le 328$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_299_to_328_le_620 {k n : ℕ} (hk_lo : 299 ≤ k) (hk_hi : k ≤ 328)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 299 328 certs_299_328
    certs_299_328_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
