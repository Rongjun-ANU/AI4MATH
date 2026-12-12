-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Sheets
import FiveCDC.SmallBounds

namespace FiveCDC.K4
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x0
  | 1 => 0x2
  | 2 => 0x2
  | 3 => 0x1
  | 4 => 0x1
  | 5 => 0x0
  | 6 => 0x2
  | 7 => 0x1
  | 8 => 0x2
  | 9 => 0x1
  | 10 => 0x0
  | 11 => 0x0
  | 12 => 0x3
  | 13 => 0x3
  | 14 => 0x0
  | 15 => 0x0
  | 16 => 0x2
  | 17 => 0x1
  | 18 => 0x1
  | 19 => 0x2
  | 20 => 0x0
  | 21 => 0x0
  | 22 => 0x3
  | 23 => 0x0
  | 24 => 0x3
  | 25 => 0x0
  | 26 => 0x0
  | 27 => 0x0
  | 28 => 0x3
  | _ => 0x3

theorem certified : Checked star masks 2 := by decide +kernel
theorem stateTotal : total (code star) = 2 := certified.total_eq bound
noncomputable def catalogue : Fin 2 ≃ State (code star) := certified.equiv bound
end FiveCDC.K4

namespace FiveCDC.Prism
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x1
  | 1 => 0xa
  | 2 => 0xb
  | 3 => 0x14
  | 4 => 0x14
  | 5 => 0x1
  | 6 => 0xa
  | 7 => 0x14
  | 8 => 0x14
  | 9 => 0xb
  | 10 => 0x1
  | 11 => 0xa
  | 12 => 0x14
  | 13 => 0xb
  | 14 => 0x14
  | 15 => 0x0
  | 16 => 0x7
  | 17 => 0x7
  | 18 => 0x18
  | 19 => 0x18
  | 20 => 0x0
  | 21 => 0x7
  | 22 => 0x18
  | 23 => 0x18
  | 24 => 0x7
  | 25 => 0x0
  | 26 => 0x7
  | 27 => 0x18
  | 28 => 0x7
  | 29 => 0x18
  | 30 => 0x0
  | 31 => 0x0
  | 32 => 0x1f
  | 33 => 0x1f
  | 34 => 0x0
  | 35 => 0x0
  | 36 => 0x0
  | 37 => 0x1f
  | 38 => 0x0
  | 39 => 0x1f
  | 40 => 0x0
  | 41 => 0x0
  | 42 => 0x0
  | 43 => 0x1f
  | _ => 0x1f

theorem certified : Checked star masks 5 := by decide +kernel
theorem stateTotal : total (code star) = 5 := certified.total_eq bound
noncomputable def catalogue : Fin 5 ≃ State (code star) := certified.equiv bound
end FiveCDC.Prism

namespace FiveCDC.Bipartite
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x0
  | 1 => 0xc3
  | 2 => 0xa5
  | 3 => 0x5a
  | 4 => 0x3c
  | 5 => 0x0
  | 6 => 0x55
  | 7 => 0xcc
  | 8 => 0xaa
  | 9 => 0x33
  | 10 => 0x0
  | 11 => 0x96
  | 12 => 0x69
  | 13 => 0xf0
  | 14 => 0xf
  | 15 => 0x0
  | 16 => 0xc3
  | 17 => 0x5a
  | 18 => 0xa5
  | 19 => 0x3c
  | 20 => 0x0
  | 21 => 0x55
  | 22 => 0x33
  | 23 => 0xaa
  | 24 => 0xcc
  | 25 => 0x0
  | 26 => 0x96
  | 27 => 0x69
  | 28 => 0xf
  | 29 => 0xf0
  | 30 => 0x0
  | 31 => 0x0
  | 32 => 0xff
  | 33 => 0xff
  | 34 => 0x0
  | 35 => 0x0
  | 36 => 0x0
  | 37 => 0xff
  | 38 => 0x0
  | 39 => 0xff
  | 40 => 0x0
  | 41 => 0x0
  | 42 => 0x0
  | 43 => 0xff
  | _ => 0xff

theorem certified : Checked star masks 8 := by decide +kernel
theorem stateTotal : total (code star) = 8 := certified.total_eq bound
noncomputable def catalogue : Fin 8 ≃ State (code star) := certified.equiv bound
end FiveCDC.Bipartite

namespace FiveCDC.Q
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x80201000
  | 1 => 0x316565955
  | 2 => 0x5e309a4da
  | 3 => 0x64983a3ac
  | 4 => 0x3cfc4e23
  | 5 => 0x80201000
  | 6 => 0x31649a95a
  | 7 => 0x42cf2b6a5
  | 8 => 0x79874e2c
  | 9 => 0x7c31c41d3
  | 10 => 0x80201000
  | 11 => 0x31649a6a5
  | 12 => 0x46996495a
  | 13 => 0x7c31c4e2c
  | 14 => 0x3ce3b1d3
  | 15 => 0x80201000
  | 16 => 0x31649a6a5
  | 17 => 0x46996495a
  | 18 => 0x3ce3b1d3
  | 19 => 0x7c31c4e2c
  | 20 => 0x1000
  | 21 => 0x1897f9db0
  | 22 => 0x7fc00603f
  | 23 => 0x67680624f
  | 24 => 0x3ff8fc0
  | 25 => 0x1000
  | 26 => 0x189606dbf
  | 27 => 0x633fb7240
  | 28 => 0x46848fcf
  | 29 => 0x7fc1f8030
  | 30 => 0x1000
  | 31 => 0x189606240
  | 32 => 0x6769f8dbf
  | 33 => 0x7fc1f8fcf
  | 34 => 0x3e07030
  | 35 => 0x1000
  | 36 => 0x189606240
  | 37 => 0x6769f8dbf
  | 38 => 0x3e07030
  | 39 => 0x7fc1f8fcf
  | 40 => 0x0
  | 41 => 0x1ffff0
  | 42 => 0x18a9fed80
  | 43 => 0x67560127f
  | 44 => 0x7ffe0000f
  | 45 => 0x0
  | 46 => 0x1ff00f
  | 47 => 0x1cffb127f
  | 48 => 0x63004ed80
  | 49 => 0x7ffe00ff0
  | 50 => 0x0
  | 51 => 0xfff
  | 52 => 0x4564ffff
  | 53 => 0x7ba9b0000
  | 54 => 0x7fffff000
  | 55 => 0x0
  | 56 => 0x0
  | 57 => 0x0
  | 58 => 0x7ffffffff
  | _ => 0x7ffffffff

theorem certified : Checked star masks 35 := by decide +kernel
theorem stateTotal : total (code star) = 35 := certified.total_eq bound
noncomputable def catalogue : Fin 35 ≃ State (code star) := certified.equiv bound
end FiveCDC.Q

namespace FiveCDC.Outer
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x2f0dc7922f0df
  | 1 => 0x23f9a016d1c31
  | 2 => 0xc008492e34e
  | 3 => 0x1c32102150ea0
  | 4 => 0x10067fec80100
  | 5 => 0x2f0dc7922f0df
  | 6 => 0x10063fe94e30e
  | 7 => 0xc00856d1cb1
  | 8 => 0x1032702130e60
  | 9 => 0x2ff9800c80100
  | 10 => 0x2fe261e4d0e3e
  | 11 => 0x141e082f0c1
  | 12 => 0x5ccd1d6d70a3
  | 13 => 0x3a332e2928f5c
  | 14 => 0x1009801300100
  | 15 => 0x3e137fef5391a
  | 16 => 0xdb8e31450e01
  | 17 => 0x600cc92c744
  | 18 => 0x3cc1022af0a0
  | 19 => 0x30078010800ff
  | 20 => 0x111eb87d7c9c5
  | 21 => 0x2e41430281230
  | 22 => 0xa004800240a
  | 23 => 0x1ffe0003ffe00
  | 24 => 0x2001fffc001ff
  | 25 => 0x111eb87d7c9c5
  | 26 => 0x2e41430281230
  | 27 => 0xa004800240a
  | 28 => 0x2001fffc001ff
  | 29 => 0x1ffe0003ffe00
  | 30 => 0x11f11e0b83724
  | 31 => 0xdacfd1c7fec0
  | 32 => 0x3a5322e004818
  | 33 => 0x600c1f478003
  | 34 => 0x200e0003801ff
  | 35 => 0x2fe261e4d0e3e
  | 36 => 0x141e082f0c1
  | 37 => 0x3a332e2928f5c
  | 38 => 0x5ccd1d6d70a3
  | 39 => 0x1009801300100
  | 40 => 0x0
  | 41 => 0x0
  | 42 => 0x3ffffffffffff
  | 43 => 0x3ffffffffffff
  | 44 => 0x0
  | 45 => 0x0
  | 46 => 0x33ff9fff9ff3f
  | 47 => 0x3fffffe000000
  | 48 => 0xc006000600c0
  | 49 => 0x1ffffff
  | 50 => 0x11f11e0b83724
  | 51 => 0x3e5362e3e01ff
  | 52 => 0x5acdd0004818
  | 53 => 0xa00a1f4180c3
  | 54 => 0x200e001c7fe00
  | 55 => 0xefa676ffee1
  | 56 => 0x101221e1613cf
  | 57 => 0x50cd98006c12
  | 58 => 0x2a015e081813c
  | 59 => 0x3ff0001f80000
  | 60 => 0x0
  | 61 => 0x33ff9fff9ff3f
  | 62 => 0x1ffffff
  | 63 => 0xc006000600c0
  | 64 => 0x3fffffe000000
  | 65 => 0x0
  | 66 => 0x0
  | 67 => 0x3ffffffffffff
  | 68 => 0x0
  | 69 => 0x3ffffffffffff
  | 70 => 0x0
  | 71 => 0x0
  | 72 => 0x0
  | 73 => 0x3ffffffffffff
  | _ => 0x3ffffffffffff

theorem certified : Checked star masks 50 := by decide +kernel
theorem stateTotal : total (code star) = 50 := certified.total_eq bound
noncomputable def catalogue : Fin 50 ≃ State (code star) := certified.equiv bound
end FiveCDC.Outer

namespace FiveCDC.FirstCut
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x0
  | 1 => 0x3ffffffffffffffffffffffffc000000000000
  | 2 => 0x3ffffffffffff
  | 3 => 0x3ffffffffffffffffffffffffc000000000000
  | 4 => 0x3ffffffffffff
  | 5 => 0x0
  | 6 => 0x3ffffffffffffffffffffffffc000000000000
  | 7 => 0x3ffffffffffffffffffffffffc000000000000
  | 8 => 0x3ffffffffffff
  | 9 => 0x3ffffffffffff
  | 10 => 0x4ef76001cf1f80379c000077ab5d5d83e5c1b
  | 11 => 0x104cd48ebe013365d7867b4cf5480a238082e0
  | 12 => 0x2fb32b7141fecc9a287984b308022004412104
  | 13 => 0x3108800030e00008600000887b8023ffff000
  | 14 => 0x380001ffe00007fc003ffff00047fdc0000fff
  | 15 => 0x1f3a003f3b6006f0f6b3e000036eba5ec031a8
  | 16 => 0xd10c6f8fe07c3c63dc38787c09101802bcc56
  | 17 => 0xc40040c4800108094c10000363fd003ffc00
  | 18 => 0x32ef390701f83c39c23c78783c004421140201
  | 19 => 0x2001ff80001ff80700000ffffc9c02ffc003ff
  | 20 => 0x1f3a003f3b6006f0f6b3e000036eba5ec031a8
  | 21 => 0x32ef390701f83c39c23c78783c9101802bcc56
  | 22 => 0xc40040c4800108094c1000009c02ffc003ff
  | 23 => 0xd10c6f8fe07c3c63dc38787c0004421140201
  | 24 => 0x2001ff80001ff80700000fffff63fd003ffc00
  | 25 => 0x340add35184e43ceff4c51f13b6eba588185be
  | 26 => 0x22a13b0201b8bcb81039a2020361ce6fd43209
  | 27 => 0x4420c004013b712e967404c49030a6424256
  | 28 => 0x911c688e217c400c1e38808000345912809e1
  | 29 => 0x1ffe007fffe0000700000ffffc9c01003ffc00
  | 30 => 0x30e5aaefeb01e3cd86b08f2895db6fa10f93ec
  | 31 => 0xd1210565007d02238430790221638521b055f
  | 32 => 0x3e80531a41c0f92010c00470a21d10c30e882
  | 33 => 0x261e400800fa3c79400078f041088600e47231
  | 34 => 0x1801ff801fe00004fffff00ffce400ffc00c00
  | 35 => 0x2fdfaad0d061e53d70036f2896b5d5ffcfa244
  | 36 => 0x2d6aeae0013e405808017e28739d230c909
  | 37 => 0x32c0571609c0e9a0840104709422c0c0f1482
  | 38 => 0x14f1790f01020040823c00887d08c221f07030
  | 39 => 0x380000001ffff803fffffff000780200000fff
  | 40 => 0x2b30dcd0cc901d3e09c36f2fec000027f1fe5f
  | 41 => 0x104e022010012081d206fb5b17cf33f1b04be9
  | 42 => 0x2c9f2e002162c200203994f401400c084e3586
  | 43 => 0x17e1f10f020c0040043c0080fab0c01e0f8030
  | 44 => 0x1ffffffffffffc00000003fffc0000000
  | 45 => 0x1daefbe5800003cdeded4000021b04a49
  | 46 => 0x251041a00000032121283ffc1e4fb5b6
  | 47 => 0x13e0f17f1e1c0786f81c0f0f3ab3c1ae338bd0
  | 48 => 0x2c1f0e80e1e3f87907e3f0f0c54c3e51cc742f
  | 49 => 0x3ffffe00000007ffffc0000003c003c0000000
  | 50 => 0x30e5ab3504bfbbcd868c51f641db6f80bfd9a5
  | 51 => 0xd12107340467022384026b10a29c44c54b0e9
  | 52 => 0x1008f44eba000814f9100f48309210a2036352
  | 53 => 0xa014e88e119c40047e388008444b85128061e
  | 54 => 0x27fe01801fe007fb003ff00fff24033fc00c00
  | 55 => 0x4ef76001cf1f80379c000077ab5d5d83e5c1b
  | 56 => 0x2fb32b7141fecc9a287984b309480a238082e0
  | 57 => 0x104cd48ebe013365d7867b4cf4022004412104
  | 58 => 0x3108800030e0000860000088447fdc0000fff
  | 59 => 0x380001ffe00007fc003ffff003b8023ffff000
  | 60 => 0x0
  | 61 => 0x0
  | 62 => 0x3fffffffffffffffffffffffffffffffffffff
  | 63 => 0x3fffffffffffffffffffffffffffffffffffff
  | 64 => 0x0
  | 65 => 0x1daefbe5800003cdeded4000021b04a49
  | 66 => 0x251041a00000032121283ffc1e4fb5b6
  | 67 => 0x2c1f0e80e1e3f87907e3f0f0c54c3e51cc742f
  | 68 => 0x13e0f17f1e1c0786f81c0f0f3ab3c1ae338bd0
  | 69 => 0x3ffffe00000007ffffc0000003c003c0000000
  | 70 => 0x2b30dd0a232e453e09ffb1f13800000641b416
  | 71 => 0x104e020500408081d205da7a3ff0cfeffffe5f
  | 72 => 0x802080c0813a7927da6404c40c32598241a9
  | 73 => 0x40100701c1007c6fc200f8fc00301b03c0be0
  | 74 => 0x3ffffffffffff8000000000003fffc00000000
  | 75 => 0x0
  | 76 => 0x3ffffffffffffffffffffffffc000000000000
  | 77 => 0x3ffffffffffff
  | 78 => 0x3ffffffffffff
  | 79 => 0x3ffffffffffffffffffffffffc000000000000
  | 80 => 0x0
  | 81 => 0x0
  | 82 => 0x3fffffffffffffffffffffffffffffffffffff
  | 83 => 0x0
  | 84 => 0x3fffffffffffffffffffffffffffffffffffff
  | 85 => 0x0
  | 86 => 0x0
  | 87 => 0x0
  | 88 => 0x3fffffffffffffffffffffffffffffffffffff
  | _ => 0x3fffffffffffffffffffffffffffffffffffff

theorem certified : Checked star masks 150 := by decide +kernel
theorem stateTotal : total (code star) = 150 := certified.total_eq bound
noncomputable def catalogue : Fin 150 ≃ State (code star) := certified.equiv bound
end FiveCDC.FirstCut

namespace FiveCDC.NextCut
open Graph Parallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 2048
def masks (e : E) (i : Col) : Nat :=
  match e.val*5+i.val with
  | 0 => 0x3cbbb7bf2f97cdf000000000000000000000000000000025ff9aefbadf7a5ff9bfcbcdf9b9dc0000000000004cd000ff400fd400fd33000ff
  | 1 => 0x380f0f0e02fe3f8cffc0033ff00ff00ffc0041f30f0f07c07e003fc03fc007e0187ffe07ffe33ff9fff9ff3fb32ff000bf002bf002ccff000
  | 2 => 0x3444840d06832000000000000000000000000000000001a006510452085a006403432064620000001ffffffffffffffffffc000000000000
  | 3 => 0x7f0f0f1fd01c073003ffcc00ff00ff003ffbe0cf0f0f83f81ffc03fc03ff81fe78001f8001cc006000600c000000f0000f0000f000000f00
  | 4 => 0xfffffffffffffffffffffffffffffffc00000000000000000000000000003fffffe0000000000000000003ffffffffffff
  | 5 => 0x0
  | 6 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000
  | 7 => 0x3fffffffffffffffffffffffffffffffffffff
  | 8 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000
  | 9 => 0x3fffffffffffffffffffffffffffffffffffff
  | 10 => 0x0
  | 11 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000
  | 13 => 0x3fffffffffffffffffffffffffffffffffffff
  | 14 => 0x3fffffffffffffffffffffffffffffffffffff
  | 15 => 0x3f7238fc0e6a01c3c03d2f3fcd217fafc012b50baee3173bff7cc91be0bc1ec19835362030d2f0dc7922f0dfc697868e1fac730aff8f3c900
  | 16 => 0x1d0f1200d5ac00ffc24330009ff050000909f3101f0800800836c07fc80120036ae9858d023f9a016d1c31d2a8e9783157f3f5c32f0063c
  | 17 => 0x24e046e0103e520c3f0090c00242800033e442e44004e0a7499500079b342000409f5e4242200c008492e34e29471371ce3380c0300042042
  | 18 => 0x1b808101e181c03000fff0c0300c0ff00c003e1401f8005c36e200200443c01e27c081d8000dc32102150ea001487c8720c80c3f0c5081081
  | 19 => 0xff00fff003fff00000c0ffff0000fffffc008ff00ffc00003fffc0003fffffc00003ffffd0067fec801003c300000c0000c0000f0fffff
  | 20 => 0x3c98f4321fdcc33c03d2f3fcd217fafc012b50baee3171e00e626a13fc6413827fefbd9890ef0dc7922f0df8a4786715fa3a70a02bc3c9ff
  | 21 => 0x3812001c022b938c0002400ff090005ffc0948001f100fc0fe080900400806c01b15178272e10063fe94e30e618719788e57d805c1e3ff63c
  | 22 => 0x27a40ea0c056600c3f0090c00242800033e442e44004e0bd49f01042bbb1800600ab6c4404000c00856d1cb1d6b8ec8e31cc40c0300042042
  | 23 => 0x1c7071f01c80004300c00c003ffc00000fff8018f108f863b71dc01fc47c3801c04080200011032702130e600148738720380c300c5081f81
  | 24 => 0xff00fff003ff0fffff3f0000ffff000003ff700ff00000003fffc0003fffffc00003ffffeff9800c801003c300000c00033ffff0f00000
  | 25 => 0xdd003f4fb0000edfd23cdbed00004bfed35b6dd00eac0000376ec0003e93ec27df7000002fe261e4d0e3e182879783e5063ea04600faf0
  | 26 => 0x2200c0804c0001202d0024120000b40120a402200150000008910000016c1018208c000000141e082f0c12417868701af9015f890f050f
  | 27 => 0x278f0e80e18fc3dc3f0ff0ffcc0c30f033c05ee58e39c0bc49e03fc23ba1c00e27c78fe870f45ccd1d6d70a3d6bb8cb823c8c1c373a58ec8e
  | 28 => 0x1870f17f1e703c23c0f00f0033f3cf0fcc3fa11a71c63f43b61fc03dc45e3ff1d83870178f0ba332e2928f5c29447347dc373e3c8c5a71371
  | 29 => 0x3ff00ff003003fff00000c30000ffff00000c00900ff003ffffc0003fffc00003c00003ffffd009801300100c3c00000c0000c00030f00000
  | 30 => 0x348548fc0e6a3a0cfffedf3fcd2eb350032d7bfbae5da8246d8114c7e0bc1ec1983536074e23e137fef5391a7709cc879a006a1f6d49fff18
  | 31 => 0x272020a9d0400f31b3d2006ced140090012b460d6021413805c090009013da5e4020838105cdb8e31450e019cc87c9c410695bf861618fff
  | 32 => 0x1970b4077210010024000c0933f3cfa6cc00008879e6034bb63ec0381202e37a5808400020800600cc92c74429463363c4310060180066066
  | 33 => 0x2f880101e181c400c0c3f0c0300c3cf030c00f1401b940bc5be022000443c01e27c081c081003cc1022af0a002b7837820c803c0f3a081081
  | 34 => 0xffff000ffffff000003f00000000fffffc0070000ffc00003fffffffc000003ffffffffff0078010800ffc03000003ffffc0000ff00000
  | 35 => 0xbf7700000003bcf3fc3f000000fccffc33fcef000bebf1f92fddddc00000000000000277ef111eb87d7c9c5b19e4a0985ac191592c6c3618
  | 36 => 0x26f0d189dd1acf3e4ff6336ce4eb059001bbd93c61d1c1300543fc076c93c85e768e1bd9d5ee414302812304e6095e47051664a4539189c3
  | 37 => 0x3d90f2e7622e530c1b009cc931b14fa6ffe4426c39e2e3ecffabc03f8936c37a18971e4262a00a004800240a000120120a0280a0280024024
  | 38 => 0x3408800000000430c03c0000000033003cc03100004140e06d0222200000000000000018810dffe0003ffe0003ffffff00000ffffff000000
  | 39 => 0xfffffffc00000000ffffff000000000000fff00000000000003ffffffffffffffc00002001fffc001fffc000000fffff000000ffffff
  | 40 => 0xbf7700000003bcf3fc3f000000fccffc33fcef000bebf1f92fddddc00000000000000277ef111eb87d7c9c5b19e4a0985ac191592c6c3618
  | 41 => 0x3d90f2e7622e530c1b009cc931b14fa6ffe4426c39e2e3ecffabc03f8936c37a18971e4262a2e414302812304e6095e47051664a4539189c3
  | 42 => 0x26f0d189dd1acf3e4ff6336ce4eb059001bbd93c61d1c1300543fc076c93c85e768e1bd9d5c0a004800240a000120120a0280a0280024024
  | 43 => 0x3408800000000430c03c0000000033003cc03100004140e06d0222200000000000000018810e001fffc001fffc000000fffff000000ffffff
  | 44 => 0xfffffffc00000000ffffff000000000000fff00000000000003ffffffffffffffc00001ffe0003ffe0003ffffff00000ffffff000000
  | 45 => 0x348898fffa913a0c1203fcf273feb354bcc04e4d735d42e46d82622be0bff7ff5a48c1074e211f11e0b837246f21b5ffa45009f56929f05e8
  | 46 => 0x27022069500c0f3093ff0048ff140024000be20f4020113805c801009012b64e58000f8105cdacfd1c7fec0b8dffa1b40a905aa7e86e8af0
  | 47 => 0x10045786c603d23e4f00309000000a9003fa19208203c0800210005d65cdc8b80303017af8ba5322e0048180002402418063e5c945a17317
  | 48 => 0x8070f81000e07dcffcc003ffc000c00030051f18f80800012001dc23fe2001000070e28f1f4600c1f478003d40c0fc00300c20380050fc0f
  | 49 => 0x3ffff00003ffc00000000fc0000fffffffff000e00fffffffffffffc000000003fffffc0000200e0003801ff03f00000fffff00003f000000
  | 50 => 0xdd003f4fb0000edfd23cdbed00004bfed35b6dd00eac0000376ec0003e93ec27df7000002fe261e4d0e3e182879783e5063ea04600faf0
  | 51 => 0x2200c0804c0001202d0024120000b40120a402200150000008910000016c1018208c000000141e082f0c12417868701af9015f890f050f
  | 52 => 0x1870f17f1e703c23c0f00f0033f3cf0fcc3fa11a71c63f43b61fc03dc45e3ff1d83870178f0ba332e2928f5c29447347dc373e3c8c5a71371
  | 53 => 0x278f0e80e18fc3dc3f0ff0ffcc0c30f033c05ee58e39c0bc49e03fc23ba1c00e27c78fe870f45ccd1d6d70a3d6bb8cb823c8c1c373a58ec8e
  | 54 => 0x3ff00ff003003fff00000c30000ffff00000c00900ff003ffffc0003fffc00003c00003ffffd009801300100c3c00000c0000c00030f00000
  | 55 => 0x0
  | 56 => 0x0
  | 57 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 58 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 59 => 0x0
  | 60 => 0x3cbbb7bf2f97cdf000000000000000000000000000000025ff9aefbadf7a5ff9bfcbcdf9b9dc0000000000004cd000ff400fd400fd33000ff
  | 61 => 0x7f0f0f1fd01c073003ffcc00ff00ff003ffbe0cf0f0f83f81ffc03fc03ff81fe78001f8001f3ff9fff9ff3fb32ff000bf002bf002ccff000
  | 62 => 0x3444840d06832000000000000000000000000000000001a006510452085a006403432064623fffffe0000000000000000003ffffffffffff
  | 63 => 0x380f0f0e02fe3f8cffc0033ff00ff00ffc0041f30f0f07c07e003fc03fc007e0187ffe07ffe0c006000600c000000f0000f0000f000000f00
  | 64 => 0xfffffffffffffffffffffffffffffffc00000000000000000000000000000000001ffffffffffffffffffc000000000000
  | 65 => 0x8332f40d506f7fc1203fcf273feb354bcc04e4d735d42c192188d913fc5a806e5830cfef7fd1f11e0b8372423f1b500e45fddf5941af0517
  | 66 => 0x580d2f76801008009000cc480014ff243ff002c04f2f92c01a3402fc93ed37b020001001043e5362e3e01ff0bf00a1bffa92e5a7c4a17af0
  | 67 => 0x2440d38bc080f23e4f00309000000a9003fa19208203c1200441040f6d97c8dc0040211e9a85acdd000481800024024180601a36ba5e8ce8
  | 68 => 0x3008008f02f03850000c03000c0ffc0fff001002808f87c06c002202002207f01878f02f0e14a00a1f4180c3d40c00c003f0c20c80050f30f
  | 69 => 0x3ffff00003ffc00ffffff03ffff000000000fff1ff00003ffffffffc000000003fffffc0000200e001c7fe00fc0fffff0000300003f000000
  | 70 => 0x3c45f40d506cc332dc00cf273f17fab7fff80bd73e3fdde00e5504d3fc5a806e5830cd9890c0efa676ffee1926fff0961f3c4e006dc3330f
  | 71 => 0x381020100a2f538c1200900db1b00054bc1b42403d101ac0fe088010400810011a971f4272e101221e1613cf45909fff8ff8481039730f333
  | 72 => 0x2b002021d9a3d0000f603fce4eb0f000241c01ce3d200100102f8080104008276ce3ac74f450cd98006c12000360361204810343a5ccccc
  | 73 => 0x400808f02f03c60c03003000c0fcf0fc3c0210280cec72001020022002207f01878f0378f1aa015e081813c280c00c0fc0f320c800af0cf0
  | 74 => 0x3ffffffffc00000fffffffc0000000000000fffe0000003fffffffffffffffffc00000000003ff0001f80000fff0000000003ffffc0000000
  | 75 => 0x547547551d474d531d547000000000025f066ec46dc865f0673cb3239b6200000000000000000000000000000000000000
  | 76 => 0x380f0f0e02fe3f8cffc0033ff00ff00ffc00be0cf0f0f83f8e03c3c3c3c3f8e02b80fe380fe33ff9fff9ff3f4cd00fff40ffd40ffd3300fff
  | 77 => 0xab8ab8aae2b8b2ace2ab800000000001a0f9913b92379a0f98c34cdc649dffffffe000000ffffffffffffc000000000000
  | 78 => 0x7f0f0f1fd01c073003ffcc00ff00ff003ff41f30f0f07c071fc3c3c3c3c071fd47f01c7f01cc006000600c0b32ff000bf002bf002ccff000
  | 79 => 0x3ffffffffffffff000000000000000000000ffffffffffc00000000000000000000000000000000001ffffff0000000000003ffffffffffff
  | 80 => 0x547547551d474d531d547000000000025f066ec46dc865f0673cb3239b6200000000000000000000000000000000000000
  | 81 => 0x7f0f0f1fd01c073003ffcc00ff00ff003ff41f30f0f07c071fc3c3c3c3c071fd47f01c7f01f3ff9fff9ff3f4cd00fff40ffd40ffd3300fff
  | 82 => 0xab8ab8aae2b8b2ace2ab800000000001a0f9913b92379a0f98c34cdc649dc000001ffffff0000000000003ffffffffffff
  | 83 => 0x380f0f0e02fe3f8cffc0033ff00ff00ffc00be0cf0f0f83f8e03c3c3c3c3f8e02b80fe380fe0c006000600c0b32ff000bf002bf002ccff000
  | 84 => 0x3ffffffffffffff000000000000000000000ffffffffffc00000000000000000000000000003fffffe000000ffffffffffffc000000000000
  | 85 => 0x3cbbb7bf2f97cdf547547551d474d531d5470000000000000ffc03fc03fc00ffcc00ffc00ffc0000000000004cd000ff400fd400fd33000ff
  | 86 => 0xfffffffffffff003fc03fc03ff0033ff003ff000000000000000fffffffffffffffffffffffff
  | 87 => 0x3444840d068320ab8ab8aae2b8b2ace2ab80000000000000ffc03fc03fc00ffcc00ffc00fffffffffffffff0000000000000000000000000
  | 88 => 0xfffffffffffff003fc03fc03ff0033ff003ff000000000000000b32fff00bff02bff02ccfff00
  | 89 => 0x3fffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000003ffffffffffff0000000000000000000000000
  | 90 => 0x0
  | 91 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000
  | 92 => 0x3fffffffffffffffffffffffffffffffffffff
  | 93 => 0x3fffffffffffffffffffffffffffffffffffff
  | 94 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000
  | 95 => 0x0
  | 96 => 0x0
  | 97 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 98 => 0x0
  | 99 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 100 => 0x0
  | 101 => 0x0
  | 102 => 0x0
  | 103 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem certified : Checked star masks 450 := by decide +kernel
theorem stateTotal : total (code star) = 450 := certified.total_eq bound
noncomputable def catalogue : Fin 450 ≃ State (code star) := certified.equiv bound
end FiveCDC.NextCut
