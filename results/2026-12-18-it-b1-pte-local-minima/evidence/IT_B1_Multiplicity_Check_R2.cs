using System;

// Normalized monic, x^(d-1) coefficient zero. For these (p,d), gcd(d,p-1)=1,
// so input scaling and translation preserve the multiset of polynomial values
// and reduce all degree-d polynomials to this form. Independent exact search.
public static class ITB1MultiplicityCheck {
    private static int P,D,Best;
    private static long Leaves;
    private static int[][][] terms;
    private static int[][] work;
    private static int[] coeff,bestCoeff;
    private static void Search(int k, int[] cur) {
        if (k==0) {
            for(int c=0;c<P;c++) {
                Leaves++;
                int sum=0;
                for(int x=0;x<P;x++) {
                    int r=cur[x]+c; if(r>=P) r-=P;
                    sum+=Math.Min(r,P-r);
                    if(sum>Best) break;
                }
                if(sum<Best) { Best=sum; coeff[0]=c; bestCoeff=(int[])coeff.Clone(); }
            }
            return;
        }
        int[] next=work[k];
        for(int c=0;c<P;c++) {
            coeff[k]=c;
            var t=terms[k][c];
            for(int x=0;x<P;x++) {int z=cur[x]+t[x];next[x]=z>=P?z-P:z;}
            Search(k-1,next);
        }
    }
    private static int Pow(int x,int k) {int r=1;for(int i=0;i<k;i++)r=r*x%P;return r;}
    public static string Run(int p,int d) {
        P=p;D=d;Best=100000;Leaves=0;
        terms=new int[d][][];work=new int[d][];coeff=new int[d+1];coeff[d]=1;
        for(int k=0;k<d;k++) { terms[k]=new int[P][];work[k]=new int[P];
            for(int c=0;c<P;c++) {terms[k][c]=new int[P];for(int x=0;x<P;x++)terms[k][c][x]=c*Pow(x,k)%P;}}
        int[] start=new int[P];for(int x=0;x<P;x++)start[x]=Pow(x,d);
        if(d==1) { // x, after translation; constant term zero
            Best=0;for(int x=0;x<P;x++)Best+=Math.Min(x,P-x);Leaves=1;bestCoeff=(int[])coeff.Clone();
        } else Search(d-2,start);
        return "{\"p\":"+p+",\"degree\":"+d+",\"minimum\":"+Best+",\"enumerated\":"+Leaves+",\"example_coeff_asc\":["+String.Join(",",bestCoeff)+"]}";
    }
}
