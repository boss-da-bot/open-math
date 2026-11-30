"""Pack the blocking-clause files (.pblk) that the S8 certificates are rebuilt from. Run from search/g5heavy.
Unpack with: python3 -c "import tarfile,sys; tarfile.open(sys.argv[1]).extractall()" certs/L3_pblk.tar.xz"""
import tarfile, glob, os
L0 = ['split/spec_%s.pblk' % n for n in open('split/L0_leaves.txt').read().split()]
L4 = [f for f in sorted(glob.glob('split/spec_u1s_*.pblk')) if not f.endswith(('6_p6.pblk', '6_p6_dq.pblk'))]
sets = {'L0': L0, 'L1': ['blk/s8_u4x.pblk', 'blk/s8_a4x.pblk'], 'L2': ['blk/s8_u3x.pblk'], 'L3': ['blk/s8_u2y.pblk'], 'L4': L4}
for k, fs in sets.items():
    with tarfile.open(f'certs/{k}_pblk.tar.xz', 'w:xz', preset=6) as t:
        for f in fs: t.add(f)
    print(k, len(fs), os.path.getsize(f'certs/{k}_pblk.tar.xz'), flush=True)
